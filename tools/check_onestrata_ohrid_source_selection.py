#!/usr/bin/env python3
"""Check the Lake Ohrid source selection without decoding held measurements."""

import argparse
from decimal import Decimal
from hashlib import sha256
from io import BytesIO
import json
from pathlib import Path
from xml.etree import ElementTree
from zipfile import ZipFile


SELECTION = (Path(__file__).resolve().parents[1]
             / "provenance/onestrata-r01/lake-ohrid/source-selection.json")
SHEET = {"x": "http://schemas.openxmlformats.org/spreadsheetml/2006/main"}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_original(root, original):
    path = root / original["file"]
    data = path.read_bytes()
    require(len(data) == original["bytes"] and sha256(data).hexdigest() == original["sha256"],
            f"Original bytes differ for {path.name}")
    return data


def selected_isochrones(original, selected):
    with ZipFile(BytesIO(original)) as workbook:
        strings = ElementTree.fromstring(workbook.read("xl/sharedStrings.xml"))
        rows = ElementTree.fromstring(workbook.read("xl/worksheets/sheet1.xml"))
    selected_rows = {}
    for row in rows.findall(".//x:row", SHEET):
        number = row.get("r")
        label = row.findtext(f"x:c[@r='A{number}']/x:v", namespaces=SHEET)
        if label is None or "".join(strings[int(label)].itertext()) not in selected:
            continue
        horizon = "".join(strings[int(label)].itertext())
        sample = row.findtext(f"x:c[@r='B{number}']/x:v", namespaces=SHEET)
        depth = row.findtext(f"x:c[@r='H{number}']/x:v", namespaces=SHEET)
        require(horizon not in selected_rows, "Repeated tephra horizon")
        selected_rows[horizon] = ("".join(strings[int(sample)].itertext()), Decimal(depth))
    return selected_rows


def census_depths(original, focal_column):
    metadata, _, table = original.partition(b"*/")
    require(b"Event(s):\tICDP5045-1 (DEEP)" in metadata, "Unexpected census site")
    header, *rows = table.strip().splitlines()
    columns = header.decode("utf-8").split("\t")
    require(columns[:2] == ["Depth sed [m]", "Age [ka BP]"] and len(columns[2:]) == 43,
            "Unexpected census table headings")
    require(columns[2:].count(focal_column) == 1, "Unresolved focal count column")
    depths = [Decimal(row.split(b"\t", 1)[0].decode("ascii")) for row in rows]
    require(len(depths) == len(set(depths)) == 350, "Unexpected census depth roster")
    return depths


def check(data_directory, checkpoint_directory):
    selection = json.loads(SELECTION.read_text(encoding="utf-8"))
    originals = {}
    for role, original in selection["originals"].items():
        root = checkpoint_directory if role.startswith("checkpoint_") else data_directory
        originals[role] = read_original(root, original)

    fit = selection["fit_date_controls"]
    date = selection["date_target"]
    fossil = selection["fossil_target"]
    by_horizon = {row["horizon"]: (row["sample"], Decimal(row["depth_mcd"]))
                  for row in [*fit, date]}
    require(selected_isochrones(originals["tephra_overview"], by_horizon) == by_horizon,
            "Selected isochrone or sample identity differs")
    date_depth = Decimal(date["depth_mcd"])
    depths = census_depths(originals["diatom_counts"], fossil["focal_column"])
    fossil_depth = Decimal(fossil["depth_mcd"])
    require(Decimal(fit[0]["depth_mcd"]) < date_depth < fossil_depth < Decimal(fit[1]["depth_mcd"]),
            "The selected fit horizons do not bracket both reserves")
    gap = abs(date_depth - fossil_depth)
    require([depth for depth in depths if abs(date_depth - depth) <= gap] == [fossil_depth],
            "The fossil reserve must be the unique nearest observed depth")

    vocabulary = originals["checkpoint_vocabulary"].decode("utf-8").splitlines()
    require(vocabulary[fossil["focal_token_id"]] == fossil["focal_token"]
            and vocabulary[fossil["second_exact_token_id"]] == fossil["second_exact_token"],
            "Selected token differs from the original vocabulary")
    config = json.loads(originals["checkpoint_configuration"], parse_float=Decimal)
    step = config["time_step"]
    require(step == Decimal(selection["checkpoint_age_step_ma"]), "Original age grid changed")
    require(fossil["observed_values"] is None, "The source selection must be outcome-free")
    return {
        "status": "SOURCE_SELECTION_CHECKED",
        "census_rows": len(depths),
        "date_depth_mcd": str(date_depth),
        "fossil_depth_mcd": str(fossil_depth),
        "separation_m": str(gap),
        "grid_step_ma": str(step),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data_directory", type=Path)
    parser.add_argument("checkpoint_directory", type=Path)
    args = parser.parse_args()
    print(json.dumps(check(args.data_directory, args.checkpoint_directory), sort_keys=True))


if __name__ == "__main__":
    main()
