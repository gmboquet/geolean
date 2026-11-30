#!/usr/bin/env python3
"""Render the registered W51 producer/reference proof from one selected SciCert archive."""

import argparse
from copy import deepcopy
import io
import json
from pathlib import Path
import sys
import tarfile

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.codec import raw_digest
from geolean.core.wire_document_native import MODULE, render_document
from tools.render_registered_affine_reference_input import INPUT_LIMIT, MANIFEST, original, scicert_digest

DOCUMENTS = {
    "execution_protocol": "originalExecution",
    "affine_source": "originalSource",
    "producer_output": "originalProducer",
    "reference_output": "originalReference",
}

CLAIMS = """
import RegisteredProducerSyntax

set_option maxRecDepth 100000
set_option maxHeartbeats 250000000

namespace W51RegisteredAffineProducerInput

open GeoLean.Wire
open GeoLean.Dynamics.RegisteredAffineProducer

private def compared :=
  replay pins originalExecutionValue originalSourceValue originalProducerValue originalReferenceValue

private def summary (checked : Comparison) : List Nat × Nat × ℚ :=
  (checked.producer.steps.map (fun step => step.stage.ratio),
    checked.differences.length, checked.producer.result.final.time)

theorem registeredComparisonAccepted :
    ∃ checked,
      FromOriginal pins originalExecutionBytes originalSourceBytes originalProducerBytes
        originalReferenceBytes checked ∧
      summary checked = (List.replicate 32 4, 4, 3/4) := by
  have reviewed : compared.map summary = some (List.replicate 32 4, 4, 3/4) := by decide +kernel
  obtain ⟨checked, judgment, counts⟩ := Option.map_eq_some_iff.mp reviewed
  exact ⟨checked, original_comparison originalExecutionValid originalSourceValid
    originalProducerValid originalReferenceValid judgment, counts⟩

private def updateField (field : String) (change : Value → Value) : Value → Value
  | .object fields =>
    .object (fields.map fun (key, value) => (key, if key == field then change value else value))
  | value => value

private def changedMicrostep : Value :=
  updateField "dynamics_witness" (updateField "stages" fun
    | .array (first :: stages) =>
      .array (updateField "fast_states" (fun
        | .array (start :: _ :: rest) => .array (start :: .string "1/1" :: rest)
        | value => value) first :: stages)
    | value => value) originalProducerValue

theorem changedMicrostepStillDecodes :
    (decodeProducer pins originalSourceValue changedMicrostep).isSome = true := by decide +kernel

theorem changedMicrostepRejected :
    (replayProducer pins originalSourceValue changedMicrostep).isNone = true := by decide +kernel

#print axioms registeredComparisonAccepted
#print axioms changedMicrostepStillDecodes
#print axioms changedMicrostepRejected

end W51RegisteredAffineProducerInput
""".lstrip()


def read_roles(archive_path, archive_sha256):
    with archive_path.open("rb") as stream:
        raw_archive = stream.read(INPUT_LIMIT + 1)
    if len(raw_archive) > INPUT_LIMIT or raw_digest(raw_archive) != archive_sha256:
        raise ValueError("The W51 archive differs from the selected bytes")
    with tarfile.open(fileobj=io.BytesIO(raw_archive), mode="r:gz") as archive:
        manifest = json.loads(original(archive, MANIFEST))
        if manifest["format"] != "scicert-w51-e2e-affine-producer-originals/1":
            raise ValueError("Unrecognized W51 producer publication")
        selected = {}
        for role in (*DOCUMENTS, "source_protocol", "proof_input"):
            pin = manifest["roles"][role]
            entry = manifest["files"][pin]
            if entry["path"] != "objects/" + pin.removeprefix("sha256:"):
                raise ValueError(f"Unexpected original path for {role}")
            selected[role] = original(archive, "publication/" + entry["path"], (entry["bytes"], pin))

    request = {
        "format": "scicert-independent-producer-reference/0.1",
        "profile": "independent-producer-reference/v1",
        "source_sha256": raw_digest(selected["affine_source"]),
        "producer_output_sha256": raw_digest(selected["producer_output"]),
        "reference_output_sha256": raw_digest(selected["reference_output"]),
    }
    if json.loads(selected["proof_input"]) != request:
        raise ValueError("The selected original files do not match the proof request")
    return selected


def protocol_identity(protocol):
    return scicert_digest({
        "format": "scicert-e2e-geoscience-protocol-identity/0.1",
        "protocol": {key: value for key, value in protocol.items() if key != "identity"},
    })


def check_execution(selected):
    source = json.loads(selected["source_protocol"])
    execution = json.loads(selected["execution_protocol"])
    for protocol in source, execution:
        if protocol["identity"]["digest"] != protocol_identity(protocol):
            raise ValueError("The protocol content does not match its semantic identity")
        affine, = (row for row in protocol["inputs"] if row["id"] == "affine-source")
        original_bytes = selected["affine_source"]
        if (affine["bytes"], affine["sha256"]) != (len(original_bytes), raw_digest(original_bytes)):
            raise ValueError("The affine original differs from the protocol selection")
    expected = deepcopy(source)
    source_harness, = (row for row in expected["inputs"] if row["id"] == "harness-source")
    execution_harness, = (row for row in execution["inputs"] if row["id"] == "harness-source")
    source_harness.update(bytes=execution_harness["bytes"], sha256=execution_harness["sha256"])
    expected["identity"]["digest"] = protocol_identity(expected)
    if expected != execution:
        raise ValueError("The execution copy changes a frozen input other than the harness identity")
    return execution["identity"]["digest"]


def comparison_pins(selected):
    source = json.loads(selected["affine_source"])
    producer = json.loads(selected["producer_output"])["dynamics_witness"]
    reference = json.loads(selected["reference_output"])["reference_witness"]
    source_pin = scicert_digest({"format": "scicert-e2e-producer-source/0.1", "source": source})
    producer_model = scicert_digest({
        "format": "scicert-multirate-model/0.1",
        "scheme": "frozen-slow-fast-micro-slow-macro/v1",
        "models": source["model"],
    })
    for stage in producer["stages"]:
        steps = {key: stage[key] for key in ("start", "end", "micro_steps", "slow_state", "fast_states")}
        state_pin = scicert_digest({"format": "scicert-multirate-state/0.1", **steps})
        body = {key: value for key, value in stage.items() if key not in ("state_digest", "stage_digest")}
        stage_pin = scicert_digest({
            "format": "scicert-multirate-stage/0.1", "model_digest": producer_model, "stage": body,
        })
        if (stage["state_digest"], stage["stage_digest"]) != (state_pin, stage_pin):
            raise ValueError("The original producer witness has a mismatched stage or state identity")
    model_pin = scicert_digest({"format": "scicert-e2e-affine-reference-model/0.1", "model": source["model"]})
    state_pins = ", ".join(json.dumps(scicert_digest({
        "format": "scicert-e2e-affine-reference-state/0.1",
        "source_digest": source_pin,
        **{key: row[key] for key in ("time", "state", "truncation_bound")},
    })) for row in reference["states"])
    reference_pins = f"⟨{json.dumps(source_pin)}, {json.dumps(model_pin)}, [{state_pins}]⟩"
    return f"⟨{json.dumps(check_execution(selected))}, {reference_pins}, {json.dumps(producer_model)}⟩"


def render_syntax(selected):
    checks = []
    for role, name in DOCUMENTS.items():
        checks.extend((
            f'#print axioms W51RegisteredAffineProducerInput.{name}Valid\n',
            f'#eval IO.FS.writeBinFile "reconstructed-{role}.json" (ByteArray.mk {name}Bytes.toArray)\n',
        ))
    return (
        "import GeoLean.Dynamics.RegisteredAffineProducer\n"
        f"import {MODULE}\n"
        "\nset_option maxRecDepth 100000\n"
        "set_option maxHeartbeats 250000000\n"
        "namespace W51RegisteredAffineProducerInput\n"
        "open GeoLean.Wire\n"
        f"def pins : GeoLean.Dynamics.RegisteredAffineProducer.Pins := {comparison_pins(selected)}\n"
        + "".join(render_document(name, selected[role], source_limit=INPUT_LIMIT)
                  for role, name in DOCUMENTS.items())
        + "".join(checks)
        + "end W51RegisteredAffineProducerInput\n"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", required=True, type=Path)
    parser.add_argument("--archive-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    selected = read_roles(args.archive, args.archive_sha256)
    syntax = render_syntax(selected)
    args.output.mkdir()
    (args.output / "RegisteredProducerSyntax.lean").write_text(syntax, encoding="utf-8")
    (args.output / "RegisteredProducerInput.lean").write_text(CLAIMS, encoding="utf-8")


if __name__ == "__main__":
    main()
