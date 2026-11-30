#!/usr/bin/env python3
"""Render a kernel check of the prepared Time–Geology map and formal request."""

import argparse
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.codec import raw_digest
from geolean.core.wire_document_native import MODULE, render_document


INPUT_LIMIT = 16_384

CLAIMS = """
private def reservoirSlots (rows : List Endpoint) : List (String × String) :=
  (rows.filter fun row => row.caseId == "RESERVOIR_FORMATION").map fun row =>
    (row.regime, row.nativeTask)

theorem exactSourceRoster :
    (replay mapPin originalMapValue originalRequestValue).map
      (fun rows => (rows.length, reservoirSlots rows)) =
      some (7, [("source_quality_and_thermal_maturation", "PILOT-RESERVOIR_FORMATION-R01-NATIVE"),
        ("clastic_and_carbonate_reservoir_quality", "PILOT-RESERVOIR_FORMATION-R02-NATIVE")]) := by
  decide +kernel

private def collapseReservoirPair : Value → Value
  | .object fields => .object (fields.map fun (key, value) =>
      (key, if key == "required_receipts" then
        match value with
        | .array rows => .array (rows.take 6 ++ (rows.drop 5).take 1)
        | _ => value
      else value))
  | value => value

theorem collapsedCaseKeyRejected :
    (replay mapPin originalMapValue (collapseReservoirPair originalRequestValue)).isNone = true := by
  decide +kernel

#print axioms originalMapValid
#print axioms originalRequestValid
#print axioms exactSourceRoster
#print axioms collapsedCaseKeyRejected
end TimeGeologyPreparedRoster
"""


def read_original(path, expected_sha256):
    with path.open("rb") as source:
        raw = source.read(INPUT_LIMIT + 1)
    if len(raw) > INPUT_LIMIT or raw_digest(raw) != expected_sha256:
        raise ValueError(f"Original identity differs for {path}")
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--map", required=True, type=Path)
    parser.add_argument("--map-sha256", required=True)
    parser.add_argument("--request", required=True, type=Path)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    map_bytes = read_original(args.map, args.map_sha256)
    request_bytes = read_original(args.request, args.request_sha256)
    proof = (
        "import GeoLean.Coupling.TimeGeologyRegimeRoster\n"
        f"import {MODULE}\n"
        "\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"
        "namespace TimeGeologyPreparedRoster\n"
        "open GeoLean.Wire GeoLean.Coupling.TimeGeologyRegimeRoster\n"
        f'def mapPin : String := "{args.map_sha256}"\n'
        + render_document("originalMap", map_bytes)
        + render_document("originalRequest", request_bytes)
        + CLAIMS
    )
    with args.output.open("x", encoding="utf-8") as output:
        output.write(proof)


if __name__ == "__main__":
    main()
