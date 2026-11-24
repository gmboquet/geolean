"""Render refusal of a point claim on the identical two-history evidence."""

import argparse
import json
from pathlib import Path

from render import FIXTURES, digest, render_claim


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    selected = json.loads((FIXTURES / "selection.json").read_bytes())
    control = json.loads((FIXTURES / "point-control.json").read_bytes())
    original = (FIXTURES / "claim.json").read_bytes()
    amended = (FIXTURES / "unwarranted-point.json").read_bytes()
    if digest(original) != selected["claim_sha256"] or digest(amended) != control["amended_claim_sha256"]:
        raise ValueError("Incorrect original or changed decision claim")
    baseline = json.loads(original)
    claim = json.loads(amended)
    if baseline["point"] is not None or claim != {**baseline, "point": baseline["retained"][0]}:
        raise ValueError("The refusal fixture changes exactly the requested point")
    render_claim(args.destination, "OriginalIdentificationNegative.lean.in", selected, claim)


if __name__ == "__main__":
    main()
