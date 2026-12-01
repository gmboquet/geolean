#!/usr/bin/env python3
"""Render the exact study-local Lake Ohrid freeze-before-release evidence."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess


ROOT = Path(__file__).resolve().parents[1]
PACKET = "provenance/onestrata-r01/lake-ohrid"
ISSUE = "28be4e379ba61d50b20c971548585c5fe79ad793"
RELEASE = "03763ef283265691c44770b1a2b7875368510928"
FIT = [
    ("0476a221b48c6d5e4ba7792a375a0451231a1203", "fit-control-observations.json"),
    ("d92045f8cfa49862b7c386e77c8b11b2d1a707c0", "focal-count-reference.json"),
    ("535139b92ab519c6e0ecbfbdba2c4f4d11547eca", "fit-conditioned/procedure.json"),
]
RESERVES = ["released/reserved-v5-lab.tab.gz", "released/diatom-counts.tab.gz"]


def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])


def milestone(revision, role):
    name = f"{PACKET}/{role}"
    raw = git("show", f"{revision}:{name}")
    if raw != (ROOT / name).read_bytes():
        raise ValueError(f"Retained role changed: {name}")
    sec = int(git("show", "-s", "--format=%ct", revision))
    return f'⟨⟨"sha256:{sha256(raw).hexdigest()}", {len(raw)}⟩, studyClock, {sec}⟩'


def render():
    for revision, _ in FIT:
        git("merge-base", "--is-ancestor", revision, ISSUE)
    git("merge-base", "--is-ancestor", ISSUE, RELEASE)
    for reserve in RESERVES:
        if git("ls-tree", ISSUE, "--", f"{PACKET}/{reserve}"):
            raise ValueError(f"Reserve was present in the forecast selection: {reserve}")
    clock = (ROOT / PACKET / "date-comparison-protocol.json").read_bytes()
    choices = ",\n  ".join(milestone(rev, role) for rev, role in FIT)
    return f'''import GeoLean.Scientific.ForecastChronology

namespace GeoLean.OneStrata.R01.OhridStudyCustody

open GeoLean.General

private def studyClock : SourceIndex := ⟨"sha256:{sha256(clock).hexdigest()}", {len(clock)}⟩
private def fitted : List (ClockedMilestone .inputAvailability) := [
  {choices}]
private def issue : ClockedMilestone .forecastIssue := {milestone(ISSUE, "conditioned-date-forecast-selection.json")}
private def releasedAge : ClockedMilestone .targetAvailability := {milestone(RELEASE, RESERVES[0])}
private def releasedCounts : ClockedMilestone .targetAvailability := {milestone(RELEASE, RESERVES[1])}

/-- The forecast was frozen before either reserve entered the study release.
The coordinates describe local custody, not public publication time. -/
theorem local_issue_precedes_both_releases :
    (ForecastRoster.check issue fitted releasedAge).isSome = true ∧
    (ForecastRoster.check issue fitted releasedCounts).isSome = true ∧
    releasedAge.source ≠ releasedCounts.source := by
  decide +kernel

theorem target_at_issue_refused :
    (ForecastRoster.check issue fitted {{ releasedCounts with coordinate := issue.coordinate }}).isNone = true := by
  decide +kernel

#print axioms local_issue_precedes_both_releases
#print axioms target_at_issue_refused

end GeoLean.OneStrata.R01.OhridStudyCustody
'''


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    raw = render()
    with args.output.open("x") as out:
        out.write(raw)


if __name__ == "__main__":
    main()
