#!/usr/bin/env python3
"""Reconstruct the frozen Hull repeat-survey comparison from the two provider CSVs."""

import argparse
import csv
import hashlib
import json
from fractions import Fraction
from pathlib import Path
from statistics import median


def digest(path):
    with path.open("rb") as stream:
        return "sha256:" + hashlib.file_digest(stream, "sha256").hexdigest()


def project(path, expected_digest, coordinates, nodata):
    if digest(path) != expected_digest:
        raise ValueError(f"Unexpected original bytes in {path}")
    selected = {}
    with path.open(newline="", encoding="utf-8") as stream:
        reader = csv.reader(stream)
        if next(reader) != ["X", "Y", "Z"]:
            raise ValueError(f"Unexpected original survey header in {path}")
        for row in reader:
            if len(row) != 3:
                raise ValueError(f"Malformed original survey row in {path}")
            x, y = int(row[0]), int(row[1])
            if (x, y) in coordinates:
                if (x, y) in selected:
                    raise ValueError(f"Repeated selected coordinate in {path}: {(x, y)}")
                value = Fraction(row[2])
                selected[x, y] = None if value == nodata else value
    if selected.keys() != coordinates:
        raise ValueError(f"Missing registered coordinates in {path}")
    return selected


def render_q(value):
    return f"{value.numerator}/{value.denominator}"


def summarize_band(points, opening, closing):
    opening_valid = [opening[p] for p in points if opening[p] is not None]
    paired = [
        (opening[p], closing[p])
        for p in points
        if opening[p] is not None and closing[p] is not None
    ]
    if not paired:
        raise ValueError("A frozen band has no paired valid elevations")
    before, after = zip(*paired, strict=True)
    return {
        "opening_valid": len(opening_valid),
        "paired_valid": len(paired),
        "opening_only": len(opening_valid) - len(paired),
        "closing_only": sum(closing[p] is not None for p in points) - len(paired),
        "opening_original_mask_median_m": median(opening_valid),
        "opening_paired_mask_median_m": median(before),
        "closing_paired_mask_median_m": median(after),
        "paired_change_median_m": median(y - x for x, y in paired),
        "nominal_changed_pixels": sum(x != y for x, y in paired),
    }


def summarize_section(start, width, bands, opening, closing, registered_opening):
    stop = start + width
    statistics = {
        name: summarize_band(
            [(x, y) for x in range(start, stop) for y in range(low, high + 1)],
            opening,
            closing,
        )
        for name, (low, high) in bands.items()
    }
    if registered_opening["x_pixel_inclusive"] != [start, stop - 1]:
        raise ValueError("Unexpected opening section coordinates")
    for band, values in statistics.items():
        if (
            values["opening_valid"] != registered_opening["valid_pixel_count_by_band"][band]
            or values["opening_original_mask_median_m"]
            != Fraction(registered_opening["median_elevation_m_by_band"][band])
        ):
            raise ValueError("Original opening projection differs from the frozen support")

    def relief(key):
        return [statistics[band][key] - statistics["centre"][key] for band in ("left", "right")]

    before = relief("opening_paired_mask_median_m")
    after = relief("closing_paired_mask_median_m")
    return {
        "x_pixel_inclusive": [start, stop - 1],
        "bands": {band: {k: render_q(v) if isinstance(v, Fraction) else v for k, v in values.items()}
                  for band, values in statistics.items()},
        "nominal_flank_minus_centre_m": {
            "opening": list(map(render_q, before)),
            "closing": list(map(render_q, after)),
        },
        "nominal_central_trough": {
            "opening": min(before) > 0,
            "closing": min(after) > 0,
        },
    }


def replay(selection_path, support_path, opening_path, closing_path, closing_digest):
    selection = json.loads(selection_path.read_bytes())
    if (
        selection["format"] != "geolean-river-r01-hull-repeat-survey-selection/1"
        or digest(support_path) != selection["opening_support_sha256"]
        or closing_path.stat().st_size != selection["closing_expected_bytes"]
    ):
        raise ValueError("The original selection, support or closing file does not match")
    support = json.loads(support_path.read_bytes())
    bands = selection["bands_y_pixel"]
    start = selection["section_x_pixel_start"]
    width = selection["section_x_pixel_width"]
    count = selection["section_count"]
    if (
        support["pixel_m"] != selection["pixel_m"]
        or support["y_pixel_by_band"] != bands
        or support["opening_scan_sha256"] != selection["opening_sha256"]
        or support["first_interval_clock_sha256"] != selection["clock_sha256"]
        or len(support["sections"]) != count
    ):
        raise ValueError("The opening projection conflicts with the selected chart")
    coordinates = {
        (x, y)
        for x in range(start, start + width * count)
        for low, high in bands.values()
        for y in range(low, high + 1)
    }
    nodata = Fraction(selection["no_data"])
    opening = project(opening_path, selection["opening_sha256"], coordinates, nodata)
    closing = project(closing_path, closing_digest, coordinates, nodata)
    sections = [
        summarize_section(start + i * width, width, bands, opening, closing, section)
        for i, section in enumerate(support["sections"])
    ]
    band_results = [result for section in sections for result in section["bands"].values()]
    return {
        "format": "geolean-river-r01-hull-repeat-survey/1",
        "selection_sha256": digest(selection_path),
        "support_sha256": digest(support_path),
        "scan_original_sha256": [selection["opening_sha256"], closing_digest],
        "elapsed_seconds": selection["elapsed_seconds"],
        "no_change_predicted_m": "0/1",
        "section_count": count,
        "paired_valid_pixels": sum(row["paired_valid"] for row in band_results),
        "nominal_changed_pixels": sum(row["nominal_changed_pixels"] for row in band_results),
        "opening_only_pixels": sum(row["opening_only"] for row in band_results),
        "closing_only_pixels": sum(row["closing_only"] for row in band_results),
        "nominal_trough_sections": {
            key: sum(section["nominal_central_trough"][key] for section in sections)
            for key in ("opening", "closing")
        },
        "sections": sections,
    }


def proof_source(result):
    fields = ("opening_paired_mask_median_m", "closing_paired_mask_median_m")
    rows = []
    for section in result["sections"]:
        values = [
            Fraction(section["bands"][band][field])
            for field in fields
            for band in ("left", "centre", "right")
        ]
        terms = ", ".join(f"({value.numerator} / {value.denominator})" for value in values)
        rows.append("  ⟨" + terms + "⟩")
    cells = ",\n".join(rows)
    count = result["section_count"]
    observed = result["nominal_trough_sections"]["closing"]
    return f"""import GeoLean.RiverFormation.R01.RepeatSurvey

/- Exact same-mask band medians sourced from the two recorded provider originals. -/
namespace OriginalHullRepeatSurvey

open GeoLean.RiverFormation.R01.RepeatSurvey

def selected : List Section := [
{cells}]

theorem opening_trough_count :
    (selected.filter (fun row => decide row.openingTrough)).length = {count} := by
  decide +kernel

theorem closing_trough_count :
    (selected.filter (fun row => decide row.closingTrough)).length = {observed} := by
  decide +kernel

theorem first_trough_observation_refused (row : Section) (member : row ∈ selected) :
    ¬row.firstObservedTrough := by
  have allOpening : selected.all (fun point => decide point.openingTrough) = true := by
    decide +kernel
  exact row.openingTrough_excludes_firstObservation
    (of_decide_eq_true (List.all_eq_true.mp allOpening row member))

theorem nominal_persistence_refused (row : Section) (member : row ∈ selected) :
    ¬row.nominalPersistence := by
  have changed : selected.all (fun point => decide (point.closingCentre ≠ point.openingCentre)) =
      true := by
    decide +kernel
  exact row.centre_median_changed_excludes_nominalPersistence
    (of_decide_eq_true (List.all_eq_true.mp changed row member))

#print axioms opening_trough_count
#print axioms closing_trough_count
#print axioms first_trough_observation_refused
#print axioms nominal_persistence_refused

end OriginalHullRepeatSurvey
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for role in ("selection", "opening-support", "opening-scan", "closing-scan"):
        parser.add_argument(f"--{role}", type=Path, required=True)
    parser.add_argument("--closing-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--lean-output", type=Path)
    args = parser.parse_args()
    result = replay(
        args.selection, args.opening_support, args.opening_scan, args.closing_scan, args.closing_sha256,
    )
    with args.output.open("x", encoding="utf-8") as output:
        json.dump(result, output, indent=2, sort_keys=True)
        output.write("\n")
    if args.lean_output:
        with args.lean_output.open("x", encoding="utf-8") as proof:
            proof.write(proof_source(result))


if __name__ == "__main__":
    main()
