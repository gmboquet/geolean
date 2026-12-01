#!/usr/bin/env python3
"""Project the original Lake Ohrid release and forecast into its Lean audit."""

import argparse
import csv
from fractions import Fraction
import io
import json
from pathlib import Path

from score_onestrata_ohrid_counts import census_rows, focal_count, load_original, prepare
from score_onestrata_ohrid_date import PACKET, compare, digest, frozen_forecast, read_original, reference


def render():
    source = json.loads(load_original(PACKET / "source-selection.json",
                                      "6aa040bdcce73eaf2374f5f64760ce81f945512a19dfa0304f44e76e3b7ee91e"))
    protocol_raw = (PACKET / "date-comparison-protocol.json").read_bytes()
    protocol = json.loads(protocol_raw)
    lab = read_original(PACKET / "released/reserved-v5-lab.tab.gz", source["originals"]["v5_laboratory"]["sha256"])
    forecast_pin = "b22192170a7ae9de0994bd2432fae5e5865f13beb950008f0d1b30ca2e15363e"
    forecast_raw = read_original(PACKET / "fit-conditioned/forecast.json", forecast_pin)
    selected = frozen_forecast(json.loads(forecast_raw), reference(protocol), digest(protocol_raw), forecast_pin)
    selected_raw = read_original(PACKET / "conditioned-date-forecast-selection.json",
                                 "9e2ca8f114fb2887224f638ea3271c572d84d6e4aac8f3ddeba44fc5e077d7a1")
    if selected != json.loads(selected_raw):
        raise ValueError("The selected score inputs differ from the original fitted forecasts")
    measured = compare(selected, digest(selected_raw), digest(protocol_raw), lab)
    if measured != json.loads((PACKET / "released/conditioned-date-score.json").read_bytes()):
        raise ValueError("The archived laboratory score does not replay")
    table = lab.partition(b"*/")[2].strip().decode()
    rows = list(csv.DictReader(io.StringIO(table), delimiter="\t"))
    tokens = [f'({json.dumps(row["Age dated [ka]"])}, {json.dumps(row["Age std e [±] (1 sigma)"])})'
              for row in rows]

    def rational(value):
        exact = Fraction(value)
        return f"({exact.numerator} / {exact.denominator})"

    arms = selected["conditioned_grid_masses"]
    census = load_original(PACKET / "released/diatom-counts.tab.gz", source["originals"]["diatom_counts"]["sha256"])
    count = prepare(source, census)
    if count != json.loads((PACKET / "focal-count-reference.json").read_bytes()):
        raise ValueError("The selected focal reference does not replay")
    by_depth, focal = census_rows(source, census)
    observed = focal_count(by_depth[Fraction(count["count_target_mcd"])], focal)
    if observed is None:
        raise ValueError("Original focal row lacks effort")
    return "\n".join([
        "namespace GeoLean.OneStrata.R01.OhridRelease",
        "def crystalTokens : List (String × String) := [" + ", ".join(tokens) + "]",
        f'def measuredMean : Rat := {rational(measured["weighted_mean_ma"])}',
        f'def measuredMSWD : Rat := {rational(measured["mswd"])}',
        f'def radiusYears : Nat := {measured["outward_analytical_radius_years"]}',
        f'def checkpointCellMass : Rat := {rational(arms["checkpoint_plus_laboratory_fit"]["7"])}',
        f'def referenceCellMass : Rat := {rational(arms["laboratory_fit_only"]["7"])}',
        f'def focalFit : Nat × Nat := ({count["focal_total"]}, {count["effort_total"]})',
        f"def focalHeld : Nat × Nat := ({observed[0]}, {observed[1]})",
        "end GeoLean.OneStrata.R01.OhridRelease",
        "",
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    with args.output.open("x") as destination:
        destination.write(render())


if __name__ == "__main__":
    main()
