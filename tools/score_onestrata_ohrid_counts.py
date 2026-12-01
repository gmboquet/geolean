#!/usr/bin/env python3
"""Fit and score the registered focal fraction using the publisher's census."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction
import gzip
from hashlib import sha256
import json
from math import comb
from pathlib import Path


PACKET = Path(__file__).resolve().parents[1] / "provenance/onestrata-r01/lake-ohrid"
SELECTION = "6aa040bdcce73eaf2374f5f64760ce81f945512a19dfa0304f44e76e3b7ee91e"
FORMAT = "geolean-onestrata-ohrid-focal-count-reference/1"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_original(path, pin):
    raw = path.read_bytes() if path.suffix != ".gz" else gzip.decompress(path.read_bytes())
    require(sha256(raw).hexdigest() == pin, f"Wrong original: {path.name}")
    return raw


def census_rows(selection, raw):
    metadata, _, data = raw.partition(b"*/")
    require(b"Event(s):\tICDP5045-1 (DEEP)" in metadata, "Unexpected census event")
    header, *rows = data.strip().splitlines()
    heading = header.decode().split("\t")
    require(heading[:2] == ["Depth sed [m]", "Age [ka BP]"] and len(heading) == 45, "Wrong census headings")
    focal = heading[2:].index(selection["fossil_target"]["focal_column"])
    by_depth = {}
    for row in rows:
        depth, _, counts = row.split(b"\t", 2)
        depth = Fraction(depth.decode())
        require(depth not in by_depth, "Repeated depth")
        by_depth[depth] = counts
    require(len(by_depth) == 350, "Wrong census roster")
    return by_depth, focal


def focal_count(raw, index):
    cells = raw.split(b"\t")
    require(len(cells) == 43, "Wrong count row width")
    if not all(cell.isdigit() for cell in cells):
        return None
    values = list(map(int, cells))
    return values[index], sum(values)


def prepare(selection, raw):
    by_depth, focal = census_rows(selection, raw)
    target = Fraction(selection["fossil_target"]["depth_mcd"])
    shallow, deep = (Fraction(role["depth_mcd"]) for role in selection["fit_date_controls"])
    fit, incomplete = [], []
    for depth, counts in sorted(by_depth.items()):
        if depth == target or not shallow < depth < deep:
            continue
        observation = focal_count(counts, focal)
        if observation is None or observation[1] == 0:
            incomplete.append(str(depth))
        else:
            fit.append({"depth_mcd": str(depth), "focal": observation[0], "reported_effort": observation[1]})
    successes, effort = (sum(item[key] for item in fit) for key in ("focal", "reported_effort"))
    require(effort > 0, "No admitted focal effort")
    return {"format": FORMAT, "selection_sha256": SELECTION, "occurrences_used": fit,
            "missing_or_zero_fit_depths_mcd": incomplete, "focal_total": successes, "effort_total": effort,
            "p": str(Fraction(successes + 1, effort + 2)), "count_target_mcd": str(target),
            "law": "Shared Laplace-smoothed binomial for both arms, conditional on the reported 43-column effort.",
            "taxon_age_response_identified": False, "reserve_opened": False}


def score(selection, raw, reference, pin, forecast_pin):
    require(reference == prepare(selection, raw), "Reference differs from the original fit census")
    by_depth, focal = census_rows(selection, raw)
    target = Fraction(reference["count_target_mcd"])
    result = {"format": "geolean-onestrata-ohrid-focal-count-result/1", "fit_reference_sha256": pin,
              "fossil_forecast_sha256": forecast_pin, "count_target_mcd": str(target),
              "census_sha256": selection["originals"]["diatom_counts"]["sha256"]}
    observation = focal_count(by_depth[target], focal)
    if observation is None or observation[1] == 0:
        return {**result, "status": "OPEN_MISSING_OR_ZERO_FOSSIL_EFFORT"}
    count, effort = observation
    p = Fraction(reference["p"])
    mass = comb(effort, count) * p**count * (1 - p)**(effort - count)
    with localcontext() as context:
        context.prec = 28
        loss = Decimal(mass.denominator).ln() - Decimal(mass.numerator).ln()
    return {**result, "status": "SCORED_SHARED_CONDITIONAL_FOCAL_LAW", "focal_count": count,
            "reported_effort": effort, "p": str(p), "negative_log_point_probability": str(loss),
            "checkpoint_minus_reference_negative_log_score": "0", "taxon_age_response_identified": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--census", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("prepare")
    release = commands.add_parser("score")
    for role in ("reference", "forecast"):
        release.add_argument(f"--{role}", type=Path, required=True)
        release.add_argument(f"--{role}-sha256", required=True)
    args = parser.parse_args()
    selection = json.loads(load_original(PACKET / "source-selection.json", SELECTION))
    raw = load_original(args.census, selection["originals"]["diatom_counts"]["sha256"])
    if args.command == "prepare":
        report = prepare(selection, raw)
    else:
        reference = json.loads(load_original(args.reference, args.reference_sha256))
        forecast = json.loads(load_original(args.forecast, args.forecast_sha256))
        fossil = forecast["targets"]["fossil_target"]
        require(forecast["format"] == "geolean-onestrata-r01-fit-conditioned-forecast/1"
                and Fraction(fossil["depth_mcd"]) == Fraction(reference["count_target_mcd"]),
                "Forecast does not select the independently sampled fossil support")
        report = score(selection, raw, reference, args.reference_sha256, args.forecast_sha256)
    with args.output.open("x") as output:
        json.dump(report, output, indent=2, sort_keys=True)
        output.write("\n")


if __name__ == "__main__":
    main()
