"""Render the one-field prospective forward refusal using the positive original bytes."""

import argparse
import json
from pathlib import Path

from render import FIXTURES, SUPPORT, digest, lean_bytes, load_originals


def refuse_observation_use(raw, control):
    old = b'"observations_used_in_projection":false'
    new = b'"observations_used_in_projection":true'
    if raw.count(old) != 1 or digest(raw) != control["base_publication_sha256"]:
        raise ValueError("Missing exact prospective observation-use field")
    amended = raw.replace(old, new, 1)
    if digest(amended) != control["amended_publication_sha256"]:
        raise ValueError("Forward refusal fixture does not match the selected control")
    return amended


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    parser.add_argument("amended_publication", type=Path)
    args = parser.parse_args()
    selection = json.loads((FIXTURES / "selected.json").read_bytes())
    control = json.loads((FIXTURES / "observation-control.json").read_bytes())
    documents = load_originals(selection)
    documents["publication"] = refuse_observation_use(documents["publication"], control)
    source = (SUPPORT / "OriginalForwardIntegralNegative.lean.in").read_text()
    source = source.replace("@DOCUMENTS@", "".join(lean_bytes(role + "Bytes", raw)
                                                    for role, raw in documents.items()))
    source = source.replace("@PINS@", ", ".join(map(json.dumps, selection["host_pins"])))
    with args.destination.open("x") as output:
        output.write(source)
    with args.amended_publication.open("xb") as output:
        output.write(documents["publication"])


if __name__ == "__main__":
    main()
