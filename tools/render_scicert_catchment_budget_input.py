#!/usr/bin/env python3
"""Stage an exact GC038 source-output comparison or a development reference."""

import argparse
import json
from pathlib import Path
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.wire_document_native import MODULE as WIRE_MODULE, render_document
from tools.approved_publication_replay import _fields, _pin, read_original


MODULE = "GeoLean.Language.V1.CatchmentBudgetOriginals"
NAMESPACE = "GC038CatchmentBudgetInput"
DECLARATION = NAMESPACE + ".originalWaterAssessment"
AGREEMENT = NAMESPACE + ".originalOutputAgreement"
OUTPUT_MODULE = "GeoLean.Language.V1.CatchmentBudgetOutput"
PUBLICATION = "scicert-w52-gc038-catchment-geolean-inputs/1"
MANIFEST = "gc038-catchment-geolean-inputs.json"
_ROLES = ("selection", "source", "inputs", "reference", "workflow", "value")
_PUBLICATION_LIMIT = Limits(bytes=4 * 1024 * 1024, depth=128, nodes=250_000)
_LIMITS = Limits(bytes=128 * 1024, depth=16, nodes=16_384, string_chars=1024)
_CODE = "GC038_CATCHMENT_BUDGET"
_OUTLET = "(.compared 20 18 22 (-2) 2 true)"
_STORAGE_112 = "(.compared 112 111 114 (-2) 1 true)"
_STORAGE_115 = "(.compared 115 111 114 1 4 false)"
_UNADJUSTED = "(.unadjusted 112 (-3) true)"
_EXPECTED = {
    "zero-residual-and-held-volume": f'.assessed (.unadjusted 112 0 true) (.compared {_STORAGE_112} {_OUTLET})',
    "signed-unadjusted-residual": f'.assessed {_UNADJUSTED} (.compared {_STORAGE_115} {_OUTLET})',
    "one-sensor-gap-not-a-zero": f'.assessed {_UNADJUSTED} (.compared .sensorGap {_OUTLET})',
    "missing-original-withdrawals": f'.assessed (.missingFluxes ["withdrawals"]) (.compared {_STORAGE_115} {_OUTLET})',
    "changed-operating-condition": f'.assessed {_UNADJUSTED} .changedCondition',
}


def render(raw, pin, case):
    require(raw_digest(raw) == pin and case in _EXPECTED, _CODE + "_SELECTION")
    original = render_document("original", raw, limits=_LIMITS, source_limit=4 * 1024 * 1024)
    return f'''import {WIRE_MODULE}
import {MODULE}
namespace {NAMESPACE}
open {MODULE}
{original}
def expected : Outcome := {_EXPECTED[case]}

theorem originalWaterAssessment :
    GeoLean.Wire.Grammar.ByteDocument originalBytes originalValue ∧
    assess originalValue = some expected := by
  exact ⟨originalValid, by decide +kernel⟩

#print axioms originalWaterAssessment
end {NAMESPACE}
'''.encode("utf-8")


def render_agreement(inputs, output):
    """Check the projected output against independent original-byte arithmetic."""
    original = render_document("supplied", inputs, limits=_LIMITS, source_limit=4 * 1024 * 1024)
    emitted = render_document("emitted", output, limits=_LIMITS, source_limit=4 * 1024 * 1024)
    return f'''import {WIRE_MODULE}
import {OUTPUT_MODULE}
namespace {NAMESPACE}
open {MODULE} {OUTPUT_MODULE}
{original}
{emitted}

theorem originalOutputAgreement :
    GeoLean.Wire.Grammar.ByteDocument suppliedBytes suppliedValue ∧
    GeoLean.Wire.Grammar.ByteDocument emittedBytes emittedValue ∧
    (assess suppliedValue).isSome = true ∧ assess suppliedValue = project? emittedValue := by
  exact ⟨suppliedValid, emittedValid, by decide +kernel, by decide +kernel⟩

#print axioms originalOutputAgreement
end {NAMESPACE}
'''.encode("utf-8")


def render_publication(path, pin):
    """Reopen the selected candidate's original input, workflow and value."""
    code = _CODE + "_PUBLICATION"
    path = Path(path).absolute()
    require(path.name == MANIFEST and _pin(pin), code)
    raw = read_original(path, _LIMITS.bytes, code)
    require(raw_digest(raw) == pin, code)
    manifest = _fields(decode(raw, _LIMITS), (
        "format", "case", "binding", "candidate", "trust_snapshot", "reference_case", "roles", "files",
        "workflow_identity", "typed_compilation_identity", "required_theorem", "handoff", "intake",
        "native_replay_established", "field_qualification_established",
    ), code)
    candidate = _fields(manifest["candidate"], ("source_digest", "build_digest", "registry_digest"), code)
    require(raw == canonical(manifest, _LIMITS) and (manifest["format"], manifest["case"]) == (PUBLICATION, "GC038")
            and manifest["required_theorem"] == AGREEMENT and manifest["binding"] == "gc038_unadjusted_water_budget"
            and manifest["handoff"] == "GL-W52-LANG01-HANDOFF" and manifest["intake"] == "GEOLEAN-IN-W52-LANG01"
            and manifest["native_replay_established"] is manifest["field_qualification_established"] is False
            and all(map(_pin, (*candidate.values(), manifest["trust_snapshot"], manifest["workflow_identity"],
                              manifest["typed_compilation_identity"]))), code)
    roles = _fields(manifest["roles"], _ROLES, code)
    require(all(map(_pin, roles.values())) and len(set(roles.values())) == len(roles), code)
    files = _fields(manifest["files"], roles.values(), code)
    originals = {}
    for role, digest in roles.items():
        entry = _fields(files[digest], ("path", "sha256", "bytes"), code)
        name = "objects/" + digest[7:]
        require(entry["path"] == name and entry["sha256"] == digest
                and type(entry["bytes"]) is int and 0 < entry["bytes"] <= _PUBLICATION_LIMIT.bytes, code, role)
        body = read_original(path.parent / name, entry["bytes"], code)
        require(len(body) == entry["bytes"] and raw_digest(body) == digest, code, role)
        originals[role] = body
    selection = _fields(decode(originals["selection"], _LIMITS), ("format", "candidate", "reference_case", "originals"), code)
    require(selection["format"] == "scicert-w52-gc038-catchment-selection/1"
            and selection["candidate"] == candidate and selection["reference_case"] == manifest["reference_case"], code)
    selected = _fields(selection["originals"], ("source", "inputs", "reference"), code)
    require(all(_fields(entry, ("path", "sha256"), code)["sha256"] == roles[role]
                for role, entry in selected.items()), code)
    workflow = decode(originals["workflow"], _PUBLICATION_LIMIT)
    value = decode(originals["value"], _LIMITS)
    reference = decode(originals["reference"], _PUBLICATION_LIMIT)
    evidence = workflow["evidence"]["execution"]
    recorded = reference["cases"][manifest["reference_case"]]

    def recorded_identity(document):
        body = {key: value for key, value in document.items() if key != "identity"}
        return raw_digest(json.dumps(body, sort_keys=True, separators=(",", ":"),
                                     ensure_ascii=False, allow_nan=False).encode("utf-8"))

    require(reference["format"] == "scicert-gc038-independent-reference/1"
            and workflow["identity"] == manifest["workflow_identity"] == recorded_identity(workflow)
            and workflow["source"]["sha256"] == evidence["source_sha256"] == roles["source"]
            and workflow["request"]["binding"] == manifest["binding"] and workflow["status"] == "COMPLETED"
            and workflow["layers"]["replay"]["status"] == "REPLAYED"
            and evidence["binding"] == manifest["binding"] and evidence["identity"] == recorded_identity(evidence)
            and evidence["outcome"] == "SUCCESS" and evidence["compiled_identity"] == manifest["typed_compilation_identity"]
            and evidence["value"] == value == recorded["expected_value"] and recorded["input_sha256"] == roles["inputs"]
            and recorded["entrypoint"] == manifest["binding"], code)
    return render_agreement(originals["inputs"], originals["value"])


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    inputs = parser.add_mutually_exclusive_group(required=True)
    inputs.add_argument("--original", type=Path)
    inputs.add_argument("--publication", type=Path)
    parser.add_argument("--sha256", required=True)
    parser.add_argument("--case", choices=sorted(_EXPECTED))
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        require((args.case is None) == (args.publication is not None), _CODE + "_SELECTION")
        if args.publication is not None:
            proof = render_publication(args.publication, args.sha256)
        else:
            raw = read_original(args.original.absolute(), _LIMITS.bytes, _CODE)
            proof = render(raw, args.sha256, args.case)
        with args.output.open("xb") as output:
            output.write(proof)
    except (OSError, KeyError, TypeError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
