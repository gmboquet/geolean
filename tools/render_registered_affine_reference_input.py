#!/usr/bin/env python3
"""Render a GeoLean proof input from the selected W51 producer-archive originals."""

import argparse
import io
import json
from pathlib import Path
import sys
import tarfile

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.codec import canonical, raw_digest
from geolean.core.wire_document_native import MODULE, render_document

MANIFEST = "publication/w51-e2e-producer-originals.json"
INPUT_LIMIT = 2 * 1024 * 1024

CLAIMS = """
theorem registeredReferenceAccepted :
    ∃ checked, FromOriginal pins originalSourceBytes originalReferenceBytes checked ∧
      checked.states.length = 34 := by
  have compared : (replayValues pins originalSourceValue originalReferenceValue).map
      (fun checked => checked.states.length) = some 34 := by decide +kernel
  obtain ⟨checked, replayed, rowCount⟩ := Option.map_eq_some_iff.mp compared
  exact ⟨checked, checked_original originalSourceValid originalReferenceValid replayed, rowCount⟩

private def updateField (field : String) (change : Value → Value) : Value → Value
  | .object fields =>
    .object (fields.map fun (key, value) => (key, if key == field then change value else value))
  | value => value

private def changedIntermediateTail : Value :=
  updateField "reference_witness" (updateField "states" fun
    | .array (initial :: next :: rest) =>
      .array (initial :: updateField "truncation_bound"
        (fun _ => .array [.string "0/1", .string "0/1"]) next :: rest)
    | value => value) originalReferenceValue

theorem changedTailStillDecodes :
    (decodeReference pins changedIntermediateTail).isSome = true := by decide +kernel

theorem changedIntermediateTailRejected :
    (replayValues pins originalSourceValue changedIntermediateTail).isNone = true := by decide +kernel

#print axioms registeredReferenceAccepted
#print axioms changedTailStillDecodes
#print axioms changedIntermediateTailRejected
end W51RegisteredAffineReferenceInput
"""


def original(archive, path, expected=None):
    member = archive.getmember(path)
    if not member.isfile() or member.size > INPUT_LIMIT:
        raise ValueError(f"Invalid archive member {path}")
    with archive.extractfile(member) as stream:
        data = stream.read()
    if expected is not None and (len(data), raw_digest(data)) != expected:
        raise ValueError(f"Original identity changed for {path}")
    return data


def scicert_digest(value):
    return raw_digest(b"scicert-core/0.2\0" + canonical(value))


def render_input(archive_path, archive_sha256):
    with archive_path.open("rb") as stream:
        raw_archive = stream.read(INPUT_LIMIT + 1)
    if len(raw_archive) > INPUT_LIMIT or raw_digest(raw_archive) != archive_sha256:
        raise ValueError("The W51 archive differs from the selected bytes")
    with tarfile.open(fileobj=io.BytesIO(raw_archive), mode="r:gz") as archive:
        manifest = json.loads(original(archive, MANIFEST))
        if manifest["format"] != "scicert-w51-e2e-affine-producer-originals/1":
            raise ValueError("Unrecognized W51 producer publication")
        selected = {}
        for role in ("affine_source", "reference_output"):
            pin = manifest["roles"][role]
            entry = manifest["files"][pin]
            if entry["path"] != "objects/" + pin.removeprefix("sha256:"):
                raise ValueError(f"Unexpected object path for {role}")
            selected[role] = original(archive, "publication/" + entry["path"], (entry["bytes"], pin))

    source = json.loads(selected["affine_source"])
    reference = json.loads(selected["reference_output"])["reference_witness"]
    source_pin = scicert_digest({"format": "scicert-e2e-producer-source/0.1", "source": source})
    model_pin = scicert_digest({"format": "scicert-e2e-affine-reference-model/0.1", "model": source["model"]})
    state_pins = ", ".join(json.dumps(scicert_digest({
        "format": "scicert-e2e-affine-reference-state/0.1",
        "source_digest": source_pin,
        **{name: row[name] for name in ("time", "state", "truncation_bound")},
    })) for row in reference["states"])
    return (
        "import GeoLean.Dynamics.RegisteredAffineReference\n"
        f"import {MODULE}\n"
        "\nset_option maxRecDepth 100000\n"
        "set_option maxHeartbeats 250000000\n"
        "namespace W51RegisteredAffineReferenceInput\n"
        "open GeoLean.Wire\n"
        "open GeoLean.Dynamics.RegisteredAffineReference\n"
        f"def pins : Pins := ⟨{json.dumps(source_pin)}, {json.dumps(model_pin)}, [{state_pins}]⟩\n"
        + render_document("originalSource", selected["affine_source"], source_limit=INPUT_LIMIT)
        + render_document("originalReference", selected["reference_output"], source_limit=INPUT_LIMIT)
        + CLAIMS
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--archive-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    input_source = render_input(args.archive, args.archive_sha256)
    with args.output.open("x", encoding="utf-8") as stream:
        stream.write(input_source)


if __name__ == "__main__":
    main()
