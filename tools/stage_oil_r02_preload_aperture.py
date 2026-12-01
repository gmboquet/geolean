#!/usr/bin/env python3
"""Stage two exact original-grid apertures for the Oil R02 geometry check."""

import argparse
from decimal import Decimal
from hashlib import sha256
import json
from pathlib import Path


GRID_SHA256 = "96ee7ec814a3ca2773437bc9c9553528e18c1b48a22ac82b484b63b377c651f3"
GRID_BYTES = 15_777_017
CLOSURE_SHA256 = "052a03b83e2be88ae484adaf62801749323c949266bdabfee0674d20b7e660df"
CLOSURE_BYTES = 1_565_055


def read_original(path, length, digest, role):
    with path.open("rb") as stream:
        raw = stream.read(length + 1)
    if len(raw) != length or sha256(raw).hexdigest() != digest:
        raise ValueError(f"Wrong original Flechtingen {role}")
    return raw


def stage(original, loading, destination):
    raw = read_original(original, GRID_BYTES, GRID_SHA256, "preloading grid")
    rows = raw.splitlines()
    if len(rows) != 973 or any(row.count(b"\t") != 1980 for row in rows):
        raise ValueError("Wrong aperture-grid geometry")
    row_index = len(rows) // 2
    row = rows[row_index]
    finite = [(Decimal(cell.decode("ascii")), column, cell)
              for column, cell in enumerate(row.split(b"\t")) if cell != b"NaN"]
    selection = {"low": min(finite), "high": max(finite)}
    mechanical = read_original(loading, CLOSURE_BYTES, CLOSURE_SHA256, "loading trace").splitlines()
    header, *observations = mechanical
    if header.split(b"\t") != [b"effective pressure [MPa]", b"total deformation [mm]",
                                b"fracture closure [mm]", b"matrix deformation [mm]"]:
        raise ValueError("Wrong mechanical loading columns")
    closure = [(Decimal(cell.decode("ascii")), index, cell)
               for index, (_, _, cell, _) in enumerate((row.split(b"\t") for row in observations), 1)]
    _, closure_row, maximum = max(closure)
    destination.mkdir()
    cells = {}
    for name, (_, column, source) in selection.items():
        file = f"aperture-{name}.txt"
        (destination / file).write_bytes(source)
        cells[name] = {"column_zero_based": column, "source_token": source.decode("ascii"),
                       "path": file, "sha256": "sha256:" + sha256(source).hexdigest()}
    (destination / "closure-maximum.txt").write_bytes(maximum)
    report = {"format": "geolean-oil-r02-preload-aperture-selection/1",
              "publisher": "Kluge et al. (2021), GFZ Data Services, DOI 10.5880/GFZ.4.8.2021.007",
              "source_license": "CC BY 4.0", "subject": "SBT6-BE-04-10",
              "grid_sha256": "sha256:" + GRID_SHA256, "grid_bytes": GRID_BYTES, "unit": "mm",
              "row_zero_based": row_index, "row_sha256": "sha256:" + sha256(row).hexdigest(),
              "selection": "Select the smallest and largest finite token in the original midpoint row.",
              "cells": cells, "loading": {"trace_bytes": CLOSURE_BYTES, "trace_sha256": "sha256:" + CLOSURE_SHA256,
                                          "observation_count": len(closure), "maximum_row_zero_based": closure_row,
                                          "maximum_source_token": maximum.decode("ascii"),
                                          "maximum_token_sha256": "sha256:" + sha256(maximum).hexdigest()}}
    (destination / "selection.json").write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("loading", type=Path)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    stage(args.original, args.loading, args.destination)


if __name__ == "__main__":
    main()
