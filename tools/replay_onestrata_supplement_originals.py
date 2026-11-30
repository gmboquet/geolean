"""Enclose the OneStrata supplement target marginal from selected fit originals."""

import argparse
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR, ROUND_HALF_EVEN
from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
import re


EXPORT = "scicert-onestrata-r01-fused-age-export/1"
RESULT = "geolean-onestrata-supplement-original-replay/1"
ZERO, ONE = Decimal(0), Decimal(1)
_LIMIT = 2_000_000
_EXACT_MASS = Context(prec=256)
_LOW = Context(prec=60, rounding=ROUND_FLOOR)
_HIGH = Context(prec=60, rounding=ROUND_CEILING)
_EXP = Context(prec=60, rounding=ROUND_HALF_EVEN)


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _object(entries):
    result = dict(entries)
    _require(len(result) == len(entries), "Duplicate original JSON field")
    return result


def _document(path, pin):
    with path.open("rb") as stream:
        raw = stream.read(_LIMIT + 1)
    _require(0 < len(raw) <= _LIMIT and "sha256:" + sha256(raw).hexdigest() == pin,
             "Original bytes do not match the selected SHA-256")
    value = json.loads(raw, parse_int=Decimal, parse_float=Decimal, object_pairs_hook=_object)
    _require(type(value) is dict, "Expected an original JSON object")
    return value


def _decimal(value):
    _require(type(value) in (str, Decimal), "Expected an exact decimal")
    if type(value) is str:
        _require(len(value) <= 128 and re.fullmatch(r"-?[0-9]+(?:\.[0-9]+)?(?:[eE][+-]?[0-9]+)?", value),
                 "Expected a finite decimal spelling")
        value = Decimal(value)
    _require(value.is_finite() and len(value.as_tuple().digits) <= 128
             and -220 <= value.as_tuple().exponent <= 96 and -96 <= value.adjusted() <= 96,
             "Decimal exceeds the replay limits")
    return value


def _window(value):
    _require(type(value) is list and len(value) == 2, "Expected an ordered finite age window")
    younger, older = map(_decimal, value)
    _require(ZERO <= younger <= older, "Negative or reversed age window")
    return younger, older


def _exact_sum(values):
    total = ZERO
    for value in values:
        total = _EXACT_MASS.add(total, value)
    return total


def _originals(request, metadata, export, request_pin, metadata_pin, position):
    model = metadata["model"]
    release = model["release"]
    _require(export["format"] == EXPORT and export["stage"] == "fused-before-window-single-context"
             and export["producer_input_sha256"] == request_pin and export["metadata_sha256"] == metadata_pin
             and export["release_id"] == release["release_id"]
             and export["code_git_commit"] == release["model"]["code_git_commit"],
             "Export refers to another producer request, release or inference stage")
    grid = tuple(map(_decimal, export["age_grid_ma"]))
    grid_min, grid_max, dt = map(_decimal, (model["time_min"], model["time_max"], model["time_step"]))
    _require(0 < len(grid) <= 8192 and len(grid) == model["num_time_bins"]
             and ZERO <= grid_min < grid_max and dt > ZERO
             and _EXACT_MASS.add(grid_min, _EXACT_MASS.multiply(dt, len(grid))) == grid_max,
             "Grid size, range or step differs from the original release")
    for index, age in enumerate(grid):
        lower_edge = _EXACT_MASS.add(grid_min, _EXACT_MASS.multiply(dt, index))
        _require(lower_edge < age < _EXACT_MASS.add(lower_edge, dt), "An age lies outside its registered bin")
    inference = model["inference"]
    evidence = inference["window_evidence"]
    scale, cap = (_decimal(export["window_likelihood"][key]) for key in ("scale_ma", "cap"))
    _require(evidence["mode"] == "clipped" and scale == evidence["sigma_ma"] and cap == evidence["clip"]
             and scale > ZERO and ZERO <= cap <= 100, "Window likelihood differs from the released definition")
    source, heights, requested = (request[key] for key in ("fossils", "heights", "time_windows"))
    occurrences = export["occurrences"]
    _require(request["return_positions"] is True and 1 <= position <= len(source) <= min(64, model["max_len"])
             and len(source) == len(heights) == len(requested) == len(occurrences)
             and source[position - 1] == model["mask_token"] and source.count(model["mask_token"]) == 1,
             "Expected the selected masked occurrence in the original roster")
    heights = list(map(_decimal, heights))
    _require(all(left <= right for left, right in zip(heights, heights[1:])), "Height order changed")
    rows = []
    for index, (name, height, supplied, retained) in enumerate(zip(source, heights, requested, occurrences, strict=True)):
        _require(name == retained["fossil"] and height == _decimal(retained["height_m"]), "Occurrence or height changed")
        window = _window(retained["effective_window_ma"])
        _require(supplied is None or _window(supplied) == window, "An explicit request window changed")
        weights = tuple(map(_decimal, retained["fused_probability"]))
        _require(len(weights) == len(grid) and all(ZERO <= value <= ONE for value in weights), "Invalid fused score row")
        mass = _exact_sum(weights)
        _require(_EXACT_MASS.subtract(mass, ONE).copy_abs() <= Decimal("0.000001"), "Fused row mass exceeds tolerance")
        rows.append((height, weights, window, mass))
        if index == position - 1:
            _require(supplied is not None and window == (grid_min, grid_max), "Expected the registered full-domain target window")
    return grid, rows, scale, cap


def _likelihood(grid, window, scale, cap):
    younger, older = window
    out = []
    factors = {}
    for age in grid:
        if younger <= age <= older:
            out.append((ONE, ONE))
            continue
        minuend, subtrahend = (younger, age) if age < younger else (age, older)
        distance = (_LOW.subtract(minuend, subtrahend), _HIGH.subtract(minuend, subtrahend))
        exponents = (min(_LOW.divide(distance[0], scale), cap), min(_HIGH.divide(distance[1], scale), cap))
        if exponents not in factors:
            # Decimal.exp is rounded to nearest. The adjacent representable values enclose the exact exponential.
            lower = _EXP.next_minus(_EXP.exp(exponents[1].copy_negate()))
            upper = _EXP.next_plus(_EXP.exp(exponents[0].copy_negate()))
            factors[exponents] = max(ZERO, lower), min(ONE, upper)
        out.append(factors[exponents])
    return out


def _multiply(first, second):
    return [(_LOW.multiply(a, c), _HIGH.multiply(b, d)) for (a, b), (c, d) in zip(first, second, strict=True)]


def _prefix(values):
    lower, upper = ZERO, ZERO
    out = []
    for left, right in values:
        lower, upper = _LOW.add(lower, left), _HIGH.add(upper, right)
        out.append((lower, upper))
    return out


def _target_mass(horizons, target):
    forward = horizons[0]
    for row in horizons[1:target + 1]:
        forward = _multiply(row, reversed(_prefix(reversed(forward))))
    future = [(ONE, ONE)] * len(forward)
    for row in reversed(horizons[target + 1:]):
        future = _prefix(_multiply(row, future))
    return _multiply(forward, future)


def _arm(grid, rows, position, factors, *, uniform):
    weighted = []
    for index, (height, input_score, window, _) in enumerate(rows):
        # Both occurrence normalization and a uniform grid's constant divide out of the joint law.
        weights = [(ONE, ONE)] * len(grid) if uniform else [(score, score) for score in input_score]
        weighted.append((height, weights if index == position - 1 else _multiply(weights, factors[window])))
    horizons = []
    for _, group in groupby(weighted, key=lambda item: item[0]):
        fields = iter(group)
        _, weights = next(fields)
        for _, scores in fields:
            weights = _multiply(weights, scores)
        horizons.append(weights)
    height = rows[position - 1][0]
    target = sum(h < height for h, _ in groupby(weighted, key=lambda item: item[0]))
    mass = _target_mass(horizons, target)
    total_lo, total_hi = _prefix(mass)[-1]
    _require(total_lo > ZERO, "No positive normalized path mass was established")
    mean_lo, mean_hi = _prefix(_multiply(mass, ((age, age) for age in grid)))[-1]
    return {
        "target_height_m": str(height),
        "target_mean_ma_enclosure": [str(_LOW.divide(mean_lo, total_hi)), str(_HIGH.divide(mean_hi, total_lo))],
        "target_probability_enclosures": [[str(_LOW.divide(lo, total_hi)), str(min(ONE, _HIGH.divide(hi, total_lo)))]
                                          for lo, hi in mass],
    }


def replay(request, metadata, export, *, request_pin, metadata_pin, export_pin, position):
    """Calculate both fit-only contrasts with the same non-target windows and path law."""
    grid, rows, scale, cap = _originals(request, metadata, export, request_pin, metadata_pin, position)
    factors = {window: _likelihood(grid, window, scale, cap) for window in dict.fromkeys(
        row[2] for index, row in enumerate(rows) if index != position - 1)}
    return {
        "format": RESULT, "scope": "SELECTED_SUPPLEMENT_REFERENCE_WITHOUT_FITTED_LINEAR_PRIOR",
        "request_sha256": request_pin, "metadata_sha256": metadata_pin, "export_sha256": export_pin,
        "release_id": export["release_id"], "target_position": position, "precision_digits": _LOW.prec,
        "age_grid_ma": list(map(str, grid)), "original_row_masses": [str(row[3]) for row in rows],
        "target_full_window_unary_likelihood_is_one": True,
        "forecasts": {"learned": _arm(grid, rows, position, factors, uniform=False),
                      "uniform": _arm(grid, rows, position, factors, uniform=True)},
        "historical_service_equivalence_established": False, "empirical_qualification_established": False,
    }


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("request", "metadata", "export"):
        parser.add_argument("--" + role, type=Path, required=True)
        parser.add_argument("--" + role + "-sha256", required=True)
    parser.add_argument("--target-position", required=True, type=int)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        pins = tuple(getattr(args, role + "_sha256") for role in ("request", "metadata", "export"))
        _require(len(set(pins)) == 3, "Original request, metadata and export must be distinct")
        result = replay(_document(args.request, pins[0]), _document(args.metadata, pins[1]), _document(args.export, pins[2]),
                        request_pin=pins[0], metadata_pin=pins[1], export_pin=pins[2], position=args.target_position)
        with args.output.open("x", encoding="utf-8") as stream:
            json.dump(result, stream, sort_keys=True, separators=(",", ":"))
            stream.write("\n")
    except (OSError, ValueError, ArithmeticError, TypeError, KeyError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
