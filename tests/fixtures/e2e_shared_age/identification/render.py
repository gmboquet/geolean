"""Render a decision proof on the fixed registered shared-age fixture."""

import argparse
from hashlib import sha256
import json
from pathlib import Path


FIXTURES = Path(__file__).resolve().parent
ROOT = FIXTURES.parents[3]
SUPPORT = ROOT / "tests/lean/support"


def digest(data):
    return "sha256:" + sha256(data).hexdigest()


def render(destination, assertions, claim_name="claim.json"):
    selection = json.loads((FIXTURES / "selection.json").read_bytes())
    claim_raw = (FIXTURES / claim_name).read_bytes()
    if digest(claim_raw) != selection["claim_sha256"]:
        raise ValueError("Incorrect original decision claim")
    claim = json.loads(claim_raw)
    render_claim(destination, assertions, selection, claim)


def render_claim(destination, assertions, selection, claim):
    baseline = (ROOT / selection["typed_fixture"]["path"]).read_bytes()
    if digest(baseline) != selection["typed_fixture"]["sha256"]:
        raise ValueError("Registered shared-age fixture changed")
    source = baseline.decode("utf-8")
    boundary = "\nend Identification\n\nend PosteriorPublication"
    if source.count(boundary) != 1:
        raise ValueError("Cannot locate the registered confirmation section")
    source = "import GeoLean.Historical.E2EIdentificationSource\n" + source
    draft = (SUPPORT / "OriginalIdentificationDecision.lean.in").read_text()
    histories = ", ".join(map(json.dumps, claim["retained"]))
    point = "none" if claim["point"] is None else "some " + json.dumps(claim["point"])
    draft = draft.replace("@HISTORIES@", histories).replace("@POINT@", point)
    draft = draft.replace("@ASSERTIONS@", (SUPPORT / assertions).read_text())
    with destination.open("x") as output:
        output.write(source.replace(boundary, "\n" + draft + boundary, 1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    render(args.destination, "OriginalIdentificationPositive.lean.in")


if __name__ == "__main__":
    main()
