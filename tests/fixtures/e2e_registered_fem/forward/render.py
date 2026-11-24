"""Render the GeoLean proof from the selected original development documents."""

import argparse
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
import tarfile


ROOT = Path(__file__).resolve().parents[4]
FIXTURES = Path(__file__).resolve().parent
SUPPORT = ROOT / "tests/lean/support"
ARCHIVE = FIXTURES.parent / "development-inputs.tar.gz"
SUPPLEMENTAL_ORIGINALS = {
    "source": "source-protocol.json",
    "execution": "execution-protocol.json",
    "publication": "forward_uq.json",
}


def digest(raw):
    return "sha256:" + sha256(raw).hexdigest()


def load_originals(selection):
    if digest(ARCHIVE.read_bytes()) != selection["archive_sha256"]:
        raise ValueError("Forward fixture archive digest mismatch")
    documents = {role: (FIXTURES / name).read_bytes() for role, name in SUPPLEMENTAL_ORIGINALS.items()}
    with tarfile.open(ARCHIVE, "r:gz") as archive:
        for role in ("numerical", "request", "registration"):
            documents[role] = archive.extractfile(role + ".json").read()
    if {role: digest(raw) for role, raw in documents.items()} != selection["originals"]:
        raise ValueError("Forward fixture original digest mismatch")
    return documents


def lean_bytes(name, raw):
    text = raw.decode("ascii")
    chunks = (json.dumps(text[start:start + 4096]) + ".toUTF8.data.toList"
              for start in range(0, len(text), 4096))
    return f"def {name} : List UInt8 := List.flatten [\n  " + ",\n  ".join(chunks) + "]\n"


def lean_rational(raw):
    value = Fraction(raw)
    return f"({value.numerator} / {value.denominator})"


def lean_pair(raw):
    lower, upper = map(lean_rational, raw)
    return f"({lower}, {upper})"


def projection(expected):
    rows = []
    for name in expected["history_order"]:
        limits = expected["terminal"][name]
        rows.append(f"({json.dumps(name)}, {lean_pair(limits['slow'])}, {lean_pair(limits['fast'])})")
    return ", ".join((
        lean_rational(expected["mean"]), lean_rational(expected["terminal_time"]),
        lean_pair(expected["continuum"]), lean_pair(expected["derivative_shift"]),
        "[" + ",\n    ".join(rows) + "]",
    ))


def render(destination):
    selected = json.loads((FIXTURES / "selected.json").read_bytes())
    documents = load_originals(selected)
    source = (SUPPORT / "OriginalForwardIntegralPositive.lean.in").read_text()
    source = source.replace("@DOCUMENTS@", "".join(lean_bytes(role + "Bytes", raw)
                                                    for role, raw in documents.items()))
    source = source.replace("@PINS@", ", ".join(map(json.dumps, selected["host_pins"])))
    source = source.replace("@EXPECTED@", projection(selected["expected_projection"]))
    with destination.open("x") as output:
        output.write(source)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("destination", type=Path)
    args = parser.parse_args()
    render(args.destination)


if __name__ == "__main__":
    main()
