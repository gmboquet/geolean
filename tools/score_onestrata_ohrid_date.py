#!/usr/bin/env python3
"""Compute the Lake Ohrid fit reference and score the frozen V5 date forecast."""

import argparse
import csv
from fractions import Fraction as Q
import gzip
from hashlib import sha256
from io import StringIO
import json
from math import isqrt
from pathlib import Path


PACKET = Path(__file__).resolve().parents[1] / "provenance/onestrata-r01/lake-ohrid"
STEP = Q(1, 10)
CELLS = 7000
REFERENCE = "geolean-onestrata-ohrid-fit-date-reference/1"
FORECAST = "geolean-onestrata-ohrid-date-forecast-selection/1"


def require(valid, reason):
    if not valid:
        raise ValueError(reason)


def digest(raw):
    return sha256(raw).hexdigest()


def read_original(path, pin):
    raw = path.read_bytes() if path.suffix != ".gz" else gzip.decompress(path.read_bytes())
    require(digest(raw) == pin.removeprefix("sha256:"), f"Wrong original: {path.name}")
    return raw


def reference(protocol):
    source = json.loads(read_original(PACKET / "source-selection.json", protocol["source_selection_sha256"]))
    controls = json.loads(read_original(PACKET / "fit-control-observations.json",
                                        protocol["fit_control_observations_sha256"]))["controls"]
    require([row["horizon"] for row in controls] == [row["horizon"] for row in source["fit_date_controls"]],
            "Fit controls changed")
    start, end = (Q(row["depth"]) for row in controls)
    means = [Q(row["nominal_age"]) for row in controls]
    radii = [Q(row["reported_two_sigma_radius"]) for row in controls]
    require(start < end and all(radius > 0 for radius in radii), "Invalid fit controls")
    result = {}
    for target in ("date_target", "fossil_target"):
        depth = Q(source[target]["depth_mcd"])
        require(start < depth < end, "Target leaves fit bracket")
        fraction = (depth - start) / (end - start)
        weights = (1 - fraction, fraction)
        center = sum(weight * age for weight, age in zip(weights, means, strict=True))
        spans = [2 * weight * radius for weight, radius in zip(weights, radii, strict=True)]
        frame = {"depth_mcd": str(depth), "mean_ma": str(center), "lower_ma": str(center - sum(spans) / 2),
                 "uniform_component_widths_ma": list(map(str, spans))}
        cell_start = max(0, int(Q(frame["lower_ma"]) // STEP))
        cell_end = min(CELLS, int((Q(frame["lower_ma"]) + sum(spans)) // STEP) + 1)
        frame["grid_masses"] = {str(index): str(cdf(frame, (index + 1) * STEP) - cdf(frame, index * STEP))
                                for index in range(cell_start, cell_end)}
        require(sum(map(Q, frame["grid_masses"].values())) == 1, "Fit reference leaves nominal grid")
        result[target] = frame
    return {"format": REFERENCE, "targets": result, "fitting_observations": protocol["fit_control_observations_sha256"]}


def cdf(frame, age):
    x = age - Q(frame["lower_ma"])
    a, b = map(Q, frame["uniform_component_widths_ma"])
    if x <= 0:
        return Q(0)
    if a + b <= x:
        return Q(1)
    positive = lambda t: max(0, t) ** 2
    return (positive(x) - positive(x - a) - positive(x - b) + positive(x - a - b)) / (2 * a * b)


def frozen_forecast(raw, reference_frame, protocol_pin, checkpoint_pin):
    reference_target = reference_frame["targets"]["date_target"]
    publication = raw["targets"]["date_target"]
    base = {"format": FORECAST, "protocol_sha256": protocol_pin,
            "date_forecast_original_sha256": checkpoint_pin, "date_only_reference": reference_target}
    if raw["format"] == "geolean-onestrata-r01-fit-conditioned-forecast/1":
        procedure = (PACKET / "fit-conditioned/procedure.json").read_bytes()
        require(digest(procedure) == raw["procedure_sha256"].removeprefix("sha256:")
                and Q(publication["depth_mcd"]) == Q(reference_target["depth_mcd"]), "Wrong conditioned date scope")
        arms = {}
        for arm in ("checkpoint_plus_laboratory_fit", "laboratory_fit_only"):
            cells = publication[arm]["cells"]
            masses = {}
            for cell in cells:
                index, mass = cell["cell"], Q(cell["mass"])
                require(type(index) is int and 0 <= index < CELLS and index not in masses and mass >= 0
                        and Q(cell["lower_ma"]) == index * STEP and Q(cell["upper_ma"]) == (index + 1) * STEP,
                        "Invalid conditioned cell")
                masses[index] = mass
            total = sum(masses.values())
            require(abs(total - 1) <= Q(1, 10**30), "Invalid conditioned mass")
            arms[arm] = {str(index): str(mass / total) for index, mass in sorted(masses.items())}
        return {**base, "conditioned_grid_masses": arms, "fit_procedure_sha256": digest(procedure)}

    require(raw["format"] == "geolean-onestrata-r01-unwindowed-checkpoint-marginals/1"
            and -Q(publication["height_m"]) == Q(reference_target["depth_mcd"]), "Wrong absolute date support")
    centers = list(map(Q, raw["grid_centers_ma"]))
    require(len(centers) == CELLS and all(abs(center - (index + Q(1, 2)) * STEP) < Q(1, 10000)
                                          for index, center in enumerate(centers)), "Wrong nominal grid")
    masses = list(map(Q, publication["probability"]))
    total = sum(masses)
    require(len(masses) == CELLS and min(masses) >= 0 and abs(total - 1) <= Q(1, 1000000), "Invalid age masses")
    return {**base, "checkpoint_grid_masses": [str(mass / total) for mass in masses]}


def laboratory(raw):
    _, separator, tab = raw.partition(b"*/")
    require(separator == b"*/", "Missing original laboratory metadata")
    rows = list(csv.DictReader(StringIO(tab.strip().decode()), delimiter="\t"))
    require(len(rows) == 14 and len({row["Lab label"] for row in rows}) == 14, "Wrong crystal roster")
    observed = [(row["Lab label"], Q(row["Age dated [ka]"]) / 1000, Q(row["Age std e [±] (1 sigma)"]) / 1000)
                for row in rows]
    require(all(age > 0 and error > 0 for _, age, error in observed), "Nonpositive age or error")
    total_weight = sum(1 / error**2 for _, _, error in observed)
    mean = sum(age / error**2 for _, age, error in observed) / total_weight
    mswd = sum(((age - mean) / error)**2 for _, age, error in observed) / (len(observed) - 1)
    radius_square_years = 4 * max(1, mswd) * 10**12 / total_weight
    years = isqrt(radius_square_years.numerator // radius_square_years.denominator)
    if years**2 < radius_square_years:
        years += 1
    return mean, mswd, years, [{"label": label, "age_ma": str(age), "analytical_sigma_ma": str(error)}
                              for label, age, error in observed]


def grid_score(weights, lower, upper):
    inside = overlap = fractional = Q(0)
    for index, weight in weights:
        a, b = STEP * index, STEP * (index + 1)
        width = min(b, upper) - max(a, lower)
        if width > 0:
            overlap += weight
            fractional += weight * width / STEP
            if a >= lower and b <= upper:
                inside += weight
    return {"contained_cell_mass": str(inside), "overlapping_cell_mass": str(overlap),
            "uniform_within_cell_mass": str(fractional)}


def compare(forecast, forecast_sha256, protocol_sha256, raw):
    require(forecast["format"] == FORECAST and forecast["protocol_sha256"] == protocol_sha256, "Wrong frozen forecast")
    mean, mswd, years, observed = laboratory(raw)
    lower, upper = mean - Q(years, 10**6), mean + Q(years, 10**6)
    fit = forecast["date_only_reference"]
    if "conditioned_grid_masses" in forecast:
        scores = {arm: grid_score(((int(index), Q(mass)) for index, mass in cells.items()), lower, upper)
                  for arm, cells in forecast["conditioned_grid_masses"].items()}
    else:
        scores = {"checkpoint": grid_score(enumerate(map(Q, forecast["checkpoint_grid_masses"])), lower, upper)}
    reference_result = grid_score(((int(index), Q(mass)) for index, mass in fit["grid_masses"].items()), lower, upper)
    return {"format": "geolean-onestrata-ohrid-date-comparison-result/1", "selection_sha256": forecast_sha256,
            "laboratory_original_sha256": digest(raw), "weighted_mean_ma": str(mean), "mswd": str(mswd),
            "outward_analytical_radius_years": years, "analytical_band_ma": [str(lower), str(upper)],
            "original_crystals": observed, **scores, "date_only": reference_result,
            "uncoarsened_date_only_mass": str(cdf(fit, upper) - cdf(fit, lower)),
            "scope": "Conditional all-crystal analytical sensitivity on one historical reserve."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("reference")
    for command, name in (("freeze", "checkpoint"), ("score", "selection")):
        step = commands.add_parser(command)
        step.add_argument(f"--{name}", type=Path, required=True)
        step.add_argument(f"--{name}-sha256", required=True)
        if command == "score":
            step.add_argument("--laboratory", type=Path, required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    protocol_raw = (PACKET / "date-comparison-protocol.json").read_bytes()
    protocol, pin = json.loads(protocol_raw), digest(protocol_raw)
    if args.command == "reference":
        result = reference(protocol)
    elif args.command == "freeze":
        raw = json.loads(read_original(args.checkpoint, args.checkpoint_sha256))
        result = frozen_forecast(raw, reference(protocol), pin, args.checkpoint_sha256)
    else:
        source = json.loads(read_original(PACKET / "source-selection.json", protocol["source_selection_sha256"]))
        choice = json.loads(read_original(args.selection, args.selection_sha256))
        lab = read_original(args.laboratory, source["originals"]["v5_laboratory"]["sha256"])
        result = compare(choice, args.selection_sha256, pin, lab)
    with args.output.open("x") as output:
        json.dump(result, output, indent=2, sort_keys=True)
        output.write("\n")


if __name__ == "__main__":
    main()
