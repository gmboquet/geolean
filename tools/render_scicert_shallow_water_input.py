#!/usr/bin/env python3
"""Render a kernel proof from the original typed shallow-water wire."""

import argparse
from pathlib import Path
import re
import sys

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.wire_document_native import MODULE as WIRE_MODULE, render_document
from tools.approved_publication_replay import read_original


MODULE = "GeoLean.Dynamics.ShallowWaterOriginals"
NAMESPACE = "W43ShallowWaterOriginalInput"
FLUX_MODULE = "GeoLean.Dynamics.ShallowWaterFlux"
PUBLICATION = "scicert-physical-shallow-water-originals/1"
FORMAL_REQUEST = "scicert-w43-shallow-water-source-report-proof-request/1"
FORMAL_STATEMENT = "scicert-w43-shallow-water-source-report-statement/1"
DECLARATION = NAMESPACE + ".originalShallowWaterSourceReport"
PROFILE = "cartesian-fully-wet-shallow-water-rusanov/v1"
INPUTS = ("source", "model", "request", "mesh", "witness")
EXPECTATIONS = {
    "exact-report": ("originalShallowWaterReport", "matchesReview pins modelValue requestValue meshValue witnessValue reportValue = true"),
    "source-report": ("originalShallowWaterSourceReport", "(sourceMatches pins physicalSourceBytes modelValue && matchesReview pins modelValue requestValue meshValue witnessValue reportValue) = true"),
    "refused-source": ("originalShallowWaterSourceRefused", "(!sourceMatches pins physicalSourceBytes modelValue && matchesReview pins modelValue requestValue meshValue witnessValue reportValue) = true"),
    "refused-input": ("originalShallowWaterInputRefused", "(assess pins modelValue requestValue meshValue witnessValue).isNone = true"),
    "report-mismatch": ("originalShallowWaterReportRefused", "matchesReview pins modelValue requestValue meshValue witnessValue reportValue = false"),
}
AUDITS = ("wallWaterFlux_zero", "wallMomentumFlux_signed", "inventory_of_zero_local_residuals", "face_signal_sound")

_CODE = "W43_SHALLOW_WATER_ORIGINALS"
_MODEL_DOMAIN = b"scicert-core/0.2\0"
_INPUT_LIMITS = Limits(bytes=65_536, depth=12, nodes=16_384, string_chars=1024)
_ARCHIVE_LIMITS = Limits(bytes=1_048_576, depth=24, nodes=131_072, string_chars=8192)
_SOURCE_LIMIT = 8_388_608
_PIN = re.compile(r"sha256:[a-f0-9]{64}")


def _limits(role):
    return _ARCHIVE_LIMITS if role in ("model", "report") else _INPUT_LIMITS


def render(originals, sha256s, expectation="exact-report"):
    require(expectation in EXPECTATIONS, _CODE + "_EXPECTATION")
    roles = INPUTS if expectation == "refused-input" else (*INPUTS, "report")
    require(set(originals) == set(sha256s) == set(roles) and len(set(sha256s.values())) == len(roles),
            _CODE + "_ROLE")
    for role in roles:
        raw = originals[role]
        require(type(raw) is bytes and 0 < len(raw) <= _limits(role).bytes and raw_digest(raw) == sha256s[role],
                _CODE + "_ORIGINAL", role)
    model = originals["model"]
    require(canonical(decode(model, _ARCHIVE_LIMITS), _ARCHIVE_LIMITS) == model, _CODE + "_MODEL_ENCODING")
    model_digest = raw_digest(_MODEL_DOMAIN + model)
    pin_values = (sha256s["source"], model_digest, sha256s["request"], sha256s["mesh"], sha256s["witness"])
    pins = ", ".join(f'"{pin}"' for pin in pin_values)
    source = f"""import {WIRE_MODULE}
import {MODULE}
set_option maxRecDepth 100000
set_option maxHeartbeats 200000000
set_option exponentiation.threshold 1024
namespace {NAMESPACE}
open {MODULE}
def pins : Pins := ⟨{pins}⟩
"""
    if expectation in ("source-report", "refused-source"):
        source += "def physicalSourceBytes : List UInt8 := [" + ", ".join(map(str, originals["source"])) + "]\n"
    documents = [role for role in roles if role != "source"]
    for role in documents:
        source += render_document(role, originals[role], limits=_limits(role), source_limit=_SOURCE_LIMIT - len(source))
    name, condition = EXPECTATIONS[expectation]
    properties = [f"GeoLean.Wire.Grammar.ByteDocument {role}Bytes {role}Value" for role in documents]
    checked = ", ".join([*(role + "Valid" for role in documents), "by decide +kernel"])
    proposition = " ∧\n    ".join([*properties, condition])
    source += f"""
theorem {name} :
    {proposition} := by
  exact ⟨{checked}⟩

#print axioms {name}
"""
    source += "".join(f"#print axioms {FLUX_MODULE}.{lemma}\n" for lemma in AUDITS)
    source += f"end {NAMESPACE}\n"
    result = source.encode()
    require(len(result) <= _SOURCE_LIMIT, _CODE + "_SOURCE_LIMIT")
    return result


def _publication(path, publication_pin):
    path = Path(path)
    root = path.parent.resolve(strict=True)
    raw = read_original(root / path.name, _ARCHIVE_LIMITS.bytes, _CODE)
    require(raw_digest(raw) == publication_pin, _CODE + "_PUBLICATION")
    manifest = decode(raw, _ARCHIVE_LIMITS)
    require(type(manifest) is dict and set(manifest) == {"format", "profile", "model", "model_digest",
            "status", "roles", "files", "native_proof_established", "field_qualification_established"}
            and canonical(manifest, _ARCHIVE_LIMITS) == raw
            and (manifest["format"], manifest["profile"]) == (PUBLICATION, PROFILE)
            and manifest["native_proof_established"] is False and manifest["field_qualification_established"] is False,
            _CODE + "_PUBLICATION")
    roles = manifest["roles"]
    require(type(roles) is dict and set(roles) == {*INPUTS, "report"}
            and type(manifest["files"]) is dict, _CODE + "_ROLE")
    return root, manifest


def _render_publication(root, manifest, expectation):
    roles = manifest["roles"]
    originals, pins, closure = {}, {}, {}
    for role, selected in roles.items():
        require(type(selected) is dict and set(selected) == {"path", "sha256", "bytes"}, _CODE + "_ROLE", role)
        pin = selected["sha256"]
        require(type(pin) is str and _PIN.fullmatch(pin) and pin not in closure, _CODE + "_ROLE", role)
        relative = "objects/" + pin[7:]
        size = selected["bytes"]
        require(selected["path"] == relative and type(size) is int and 0 < size <= _limits(role).bytes,
                _CODE + "_ROLE", role)
        original = read_original(root / relative, size, _CODE)
        require(len(original) == size and raw_digest(original) == pin, _CODE + "_ORIGINAL", role)
        closure[pin], originals[role], pins[role] = selected, original, pin
    require(manifest["files"] == closure, _CODE + "_PUBLICATION")
    model = decode(originals["model"], _ARCHIVE_LIMITS)
    report = decode(originals["report"], _ARCHIVE_LIMITS)
    require(type(model) is dict and type(report) is dict
            and model.get("model_id") == manifest["model"]
            and raw_digest(_MODEL_DOMAIN + originals["model"]) == manifest["model_digest"]
            and report.get("physical_model_digest") == manifest["model_digest"]
            and report.get("request_sha256") == pins["request"]
            and report.get("status") == manifest["status"] and manifest["status"] in ("LOCAL_DECISION_VERIFIED", "REJECTED"),
            _CODE + "_REPORT")
    return render(originals, pins, expectation)


def render_publication(path, publication_pin, expectation="exact-report"):
    """Select the exact six-role SciCert publication and replay its report."""
    require(expectation in ("exact-report", "source-report"), _CODE + "_EXPECTATION")
    root, manifest = _publication(path, publication_pin)
    return _render_publication(root, manifest, expectation)


def render_prepared_request(path, request_pin, publication, publication_pin):
    """Use SciCert's exact source-report request only with the selected six originals."""
    code = _CODE + "_PREPARED_REQUEST"
    path = Path(path)
    raw = read_original(path.parent.resolve(strict=True) / path.name, _ARCHIVE_LIMITS.bytes, code)
    require(raw_digest(raw) == request_pin and request_pin != publication_pin, code)
    request = decode(raw, _ARCHIVE_LIMITS)
    require(type(request) is dict and canonical(request, _ARCHIVE_LIMITS) == raw
            and Path(publication).name == "shallow-water-originals.json", code)
    root, manifest = _publication(publication, publication_pin)
    roles = manifest["roles"]
    require(all(type(entry) is dict and set(entry) == {"path", "sha256", "bytes"}
                and type(entry["sha256"]) is str and _PIN.fullmatch(entry["sha256"]) for entry in roles.values()), code)
    statement = {
        "format": FORMAL_STATEMENT, "declaration": DECLARATION, "publication_sha256": publication_pin,
        "profile": PROFILE, "model": manifest["model"], "physical_model_digest": manifest["model_digest"],
        "local_decision": manifest["status"], "original_sha256": {role: entry["sha256"] for role, entry in roles.items()},
        "condition": "The admitted closed SI source matches the typed model and the finite-volume calculation matches the original report.",
    }
    expected = {
        "format": FORMAL_REQUEST, "task_id": "GL-W43-LANG01-HANDOFF", "status": "EXACT_SOURCE_REPORT_INPUTS_SELECTED",
        "publication_sha256": publication_pin, "originals": roles,
        "statement": statement, "statement_sha256": raw_digest(canonical(statement, _ARCHIVE_LIMITS)),
        "replay": {"renderer": "tools/render_scicert_shallow_water_input.py", "expectation": "source-report",
                   "required_named_axiom_audits": [DECLARATION, *(FLUX_MODULE + "." + lemma for lemma in AUDITS)]},
        "native_proof_established": False, "continuous_dynamics_enclosure_established": False,
        "field_qualification_established": False,
    }
    require(raw == canonical(expected, _ARCHIVE_LIMITS), code)
    return _render_publication(root, manifest, "source-report")


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    for name in (*INPUTS, "report"):
        parser.add_argument("--" + name, type=Path)
        parser.add_argument("--" + name + "-sha256")
    parser.add_argument("--publication", type=Path)
    parser.add_argument("--publication-sha256")
    parser.add_argument("--prepared-request", type=Path)
    parser.add_argument("--prepared-request-sha256")
    parser.add_argument("--expect", choices=EXPECTATIONS)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        require((args.publication is None) == (args.publication_sha256 is None), _CODE + "_ROLE")
        require((args.prepared_request is None) == (args.prepared_request_sha256 is None), _CODE + "_ROLE")
        selected = {role: (getattr(args, role), getattr(args, role + "_sha256")) for role in (*INPUTS, "report")}
        expectation = args.expect or "exact-report"
        if args.prepared_request is not None:
            require(args.publication is not None and args.expect in (None, "source-report")
                    and all(pair == (None, None) for pair in selected.values()), _CODE + "_ROLE")
            proof = render_prepared_request(args.prepared_request, args.prepared_request_sha256,
                                            args.publication, args.publication_sha256)
        elif args.publication is not None:
            require(all(pair == (None, None) for pair in selected.values()), _CODE + "_ROLE")
            proof = render_publication(args.publication, args.publication_sha256, expectation)
        else:
            roles = INPUTS if expectation == "refused-input" else (*INPUTS, "report")
            require(all((role in roles) == (path is not None) == (pin is not None)
                        for role, (path, pin) in selected.items()), _CODE + "_ROLE")
            originals, pins = {}, {}
            for role in roles:
                path, pins[role] = selected[role]
                path = path.parent.resolve(strict=True) / path.name
                originals[role] = read_original(path, _limits(role).bytes, _CODE)
            proof = render(originals, pins, expectation)
        with args.output.open("xb") as stream:
            stream.write(proof)
    except (OSError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
