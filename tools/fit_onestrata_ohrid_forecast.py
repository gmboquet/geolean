#!/usr/bin/env python3
"""Condition both Lake Ohrid forecast arms on common original fit dates."""

import argparse
from decimal import Decimal, localcontext
from itertools import accumulate
import json
from pathlib import Path
from struct import iter_unpack

from capture_onestrata_ohrid_forecast import FIT_CONTROLS, MASK, SELECTION, digest, require, write_json


PROCEDURE = SELECTION.parent / "fit-conditioned" / "procedure.json"


def pinned_json(path, expected):
    require(digest(path) == expected, f"Changed original: {path.name}")
    return json.loads(path.read_bytes())


def overlap_masses(edges, age, radius):
    lower, upper = age - radius, age + radius
    require(0 < radius and edges[0] <= lower < upper <= edges[-1], "Invalid lab age support")
    return tuple(max(Decimal(0), min(b, upper) - max(a, lower)) / (upper - lower)
                 for a, b in zip(edges, edges[1:]))


def monotone_marginal(emissions, selected):
    """Sum weakly decreasing age assignments, retaining the exact target row."""
    prefix = emissions[0]
    for emission in emissions[1:selected + 1]:
        older_totals = reversed(tuple(accumulate(reversed(prefix))))
        prefix = tuple(value * total for value, total in zip(emission, older_totals, strict=True))
    suffix = (Decimal(1),) * len(prefix)
    for emission in reversed(emissions[selected + 1:]):
        suffix = tuple(accumulate(value * total for value, total in zip(emission, suffix, strict=True)))
    joint = tuple(before * after for before, after in zip(prefix, suffix, strict=True))
    normalizer = sum(joint)
    require(normalizer > 0, "No monotone path with positive fitted evidence")
    return tuple(value / normalizer for value in joint)


def original_rows(folder, descriptor, rows, cells):
    name = descriptor["file"]
    require(Path(name).name == name and descriptor["rows"] == rows and descriptor["columns"] == cells
            and descriptor["bytes"] == rows * cells * 4, "Unexpected occurrence factor descriptor")
    path = folder / name
    require(path.stat().st_size == descriptor["bytes"] and digest(path) == descriptor["sha256"],
            "Changed observed occurrence factors")
    words = iter_unpack("<f", path.read_bytes())
    result = [tuple(Decimal(next(words)[0]) for _ in range(cells)) for _ in range(rows)]
    require(all(all(value.is_finite() and value >= 0 for value in row)
                and abs(sum(row) - 1) <= Decimal("0.000001") for row in result), "Invalid occurrence factor row")
    return result


def posterior_summary(edges, marginal):
    bins = [{"cell": index, "lower_ma": str(edges[index]), "upper_ma": str(edges[index + 1]),
             "mass": str(mass)} for index, mass in enumerate(marginal) if mass > 0]
    mean = sum((edges[i] + edges[i + 1]) * mass / 2 for i, mass in enumerate(marginal))
    return {"cells": bins, "mean_under_uniform_cell_density_ma": str(mean)}


def forecast(inputs, raw_marginals, forward_folder, procedure):
    spec = json.loads(procedure.read_bytes())
    require(spec["format"] == "geolean-onestrata-r01-fit-conditioned-procedure/1"
            and spec["age_order"] == "weakly_descending_cell_index_by_ascending_height"
            and spec["anchor_law"] == "uniform_within_reported_nominal_two_sigma_interval"
            and spec["held_roles"] == ["date_target", "fossil_target"] and spec["arms"] == {
                "checkpoint_plus_laboratory_fit": "original_float32_occurrence_factors",
                "laboratory_fit_only": "constant_occurrence_factors",
            }, "Unknown fit-conditioned method")
    selection = pinned_json(SELECTION, spec["source_selection_sha256"])
    fit = pinned_json(FIT_CONTROLS, spec["fit_control_sha256"])
    request = pinned_json(inputs, spec["input_sha256"])
    raw = pinned_json(raw_marginals, spec["unwindowed_marginals_sha256"])
    observation = pinned_json(forward_folder / "forecast-observation.json", spec["forward_observation_sha256"])
    require(raw["input_sha256"] == observation["input_sha256"] == spec["input_sha256"]
            and observation["marginals_sha256"] == spec["unwindowed_marginals_sha256"]
            and request["fit_control_sha256"] == spec["fit_control_sha256"], "Changed raw forward lineage")
    with localcontext() as ctx:
        ctx.prec = spec["arithmetic"]["decimal_significant_digits"]
        n = spec["cells"]["count"]
        step = Decimal(spec["cells"]["step_ma"])
        start = Decimal(spec["cells"]["youngest_edge_ma"])
        edges = tuple(start + step * i for i in range(n + 1))
        grid = [Decimal(value) for value in raw["grid_centers_ma"]]
        require(len(grid) == n and all(abs(value - (edges[i] + step / 2)) < Decimal("0.00004")
                                      for i, value in enumerate(grid)), "Observed grid does not match nominal cells")
        anchors = [(-Decimal(row["depth"]), overlap_masses(
            edges, Decimal(row["nominal_age"]), Decimal(row["reported_two_sigma_radius"])))
                   for row in fit["controls"]]
        neutral = (Decimal(1),) * n
        targets = {}
        for role in spec["held_roles"]:
            part = request["requests"][role]
            height = -Decimal(selection[role]["depth_mcd"])
            heights = [Decimal(value) for value in part["heights_m"]]
            index = part["fossils"].index(MASK)
            require(heights[index] == height and len(set(heights)) == len(heights)
                    and min(x for x, _ in anchors) < height < max(x for x, _ in anchors),
                    "Changed single-mask fit geometry")
            source = raw["targets"][role]
            rows = original_rows(forward_folder, observation["occurrence_factors"][role], len(heights), n)
            require(source["mask_position_one_based"] == index + 1
                    and [repr(float(value)) for value in rows[index]] == source["probability"],
                    "Occurrence words do not reproduce raw target")
            roster = sorted([(h, factor, neutral) for h, factor in zip(heights, rows, strict=True)] +
                            [(h, factor, factor) for h, factor in anchors])
            require(len({row[0] for row in roster}) == len(roster), "Fit age and occurrence rows share a height")
            target_index = [row[0] for row in roster].index(height)
            targets[role] = {
                "depth_mcd": str(-height),
                "checkpoint_plus_laboratory_fit": posterior_summary(edges, monotone_marginal(
                    [row[1] for row in roster], target_index)),
                "laboratory_fit_only": posterior_summary(edges, monotone_marginal(
                    [row[2] for row in roster], target_index)),
            }
        anchor_cells = [{"height_m": str(h), "cell_masses": [
            {"cell": i, "mass": str(value)} for i, value in enumerate(weights) if value > 0]}
                        for h, weights in anchors]
    return {"format": "geolean-onestrata-r01-fit-conditioned-forecast/1", "procedure_sha256": digest(procedure),
            "input_sha256": spec["input_sha256"], "forward_observation_sha256": spec["forward_observation_sha256"],
            "anchor_cells": anchor_cells, "targets": targets,
            "scope": "Conditional discrete comparison using common nominal original analytical supports"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("raw_marginals", type=Path)
    parser.add_argument("forward_directory", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    write_json(args.output, forecast(args.inputs, args.raw_marginals, args.forward_directory, PROCEDURE))


if __name__ == "__main__":
    main()
