#!/usr/bin/env python3
"""Replay the selected Time–Geology publication in the approved Lean environment."""

import argparse
from dataclasses import dataclass
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic
from typing import Callable

if not __package__:
    sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require
from geolean.core.lean_audit import audit
from geolean.core.proof_environment import MAX_MANIFEST, safe_path
from tools.approved_publication_replay import compile_approved, read_original
from tools.render_time_geology_publication_v2 import select_replay_files as select_replay_files_v2
from tools.render_time_geology_receiver_input import MANIFEST, PUBLICATION, donor_contract, select_replay_files


PREFIX = "scicert-time-geology-geolean"
REQUEST = PREFIX + "-signed-replay-request/1"
REQUEST_V2 = PREFIX + "-signed-replay-request/2"
IMPORTS = PREFIX + "-imports/1"
IMPORTS_V2 = PREFIX + "-imports/2"
REPORT = "geolean-time-geology-signed-consumer-replay/1"
REPORT_V2 = "geolean-time-geology-signed-consumer-replay/2"
TASK = "GL-L-TIME-GEOLOGY-HANDOFF"
CASE = "L-TIME-GEOLOGY"
REGIME = "cross-pilot-link"
UPSTREAM = ("GL-W43-PIL01", "GL-W44-PIL01")
DECLARATIONS = {
    "receiver_registration_roster": "TimeGeologyReceiverInput.receiverRegistrationRoster",
    "receiver_original_identity": "TimeGeologyReceiverInput.receiverOriginalIdentity",
    "receiver_arm_projection": "TimeGeologyReceiverInput.receiverArmProjection",
    "receiver_regime_alias_refused": "TimeGeologyReceiverInput.receiverRegimeAliasRefused",
}
OBLIGATIONS = {
    "receiver_registration_roster": "Check all mapped case and regime registrations and both input arms against the original roster.",
    "receiver_original_identity": "Check each receiver original's exact case, regime, receiver and input-arm identity against the registered role.",
    "receiver_arm_projection": "Check both original receiver arms on the selected fitted joint vertices, including the mapped time and material quantities.",
    "receiver_regime_alias_refused": "Keep each same-case regime and both arms distinct in the original receiver roster and byte assignments.",
}
DECLARATIONS_V2 = {
    **DECLARATIONS,
    "receiver_material_law": "TimeGeologyMaterialLawInput.receiverMaterialLaw",
    "receiver_fit_chronology": "TimeGeologyFitChronologyInput.receiverFitChronology",
}
OBLIGATIONS_V2 = {
    **OBLIGATIONS,
    "receiver_material_law": "Recompute the historical material and explicitly selected modern transport laws for every mapped receiver arm.",
    "receiver_fit_chronology": "Reconstruct both fitted chronologies and exact calibration cells from the selected fit-only originals.",
}


@dataclass(frozen=True)
class _ReplayProfile:
    version: int
    imports_format: str
    report_format: str
    declarations: dict[str, str]
    obligations: dict[str, str]
    render: Callable[[Path, str], dict[str, bytes]]


_PROFILES = {
    REQUEST: _ReplayProfile(1, IMPORTS, REPORT, DECLARATIONS, OBLIGATIONS, select_replay_files),
    REQUEST_V2: _ReplayProfile(2, IMPORTS_V2, REPORT_V2, DECLARATIONS_V2, OBLIGATIONS_V2, select_replay_files_v2),
}
_CONTEXT_PINS = ("publication_sha256", "proof_request_sha256", "endpoint_report_sha256", "regime_root_sha256")
_CONTEXT = (*_CONTEXT_PINS, "candidate", "case_id", "regime_cell", "conditional_decisions", "evidence_available_at")
_SIGNED = ("geolean_revision", "proof_environment_sha256", "compiler_sha256", "import_inventory_sha256", "claims",
           "upstream", "remaining_premises")
_UPSTREAM_PINS = ("handoff_sha256", "proof_root_sha256")
_CANDIDATE = ("source_digest", "build_digest", "registry_digest")
_META = Limits(bytes=4 * 1024 * 1024, depth=32, nodes=96_000)
_MAX_ORIGINAL = 64 * 1024 * 1024
_TIMEOUT = 210
_CODE = "TIME_GEOLOGY_SIGNED_REPLAY"
_PIN = re.compile(r"sha256:[a-f0-9]{64}")


def _pin(value):
    return type(value) is str and _PIN.fullmatch(value) is not None


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def _load(path, *, pin=None, limit=_META.bytes, code=_CODE):
    raw = read_original(path, limit, code)
    require(pin is None or (_pin(pin) and raw_digest(raw) == pin), code, str(path))
    return raw


def _json(raw, code):
    value = decode(raw, _META)
    require(type(value) is dict and canonical(value, _META) == raw, code)
    return value


def _reference(root, ref, expected_path, expected_pin, code):
    _fields(ref, ("path", "sha256"), code)
    require(ref["path"] == expected_path and _pin(ref["sha256"])
            and (expected_pin is None or ref["sha256"] == expected_pin), code)
    path = root / safe_path(ref["path"])
    require(path.resolve(strict=True) == path and path.is_file(), code, ref["path"])
    return path


def _request(raw):
    code = _CODE + "_REQUEST"
    document = _fields(_json(raw, code), (
        "format", "task_id", "context", *_SIGNED, "inputs", "compiler", "statements", "upstream_artifacts",
    ), code)
    format_id = document["format"]
    require(type(format_id) is str and format_id in _PROFILES and document["task_id"] == TASK
            and type(document["geolean_revision"]) is str and re.fullmatch(r"[0-9a-f]{40}", document["geolean_revision"])
            and all(_pin(document[key]) for key in ("proof_environment_sha256", "compiler_sha256", "import_inventory_sha256")),
            code)
    context = _fields(document["context"], _CONTEXT, code)
    candidate = _fields(context["candidate"], _CANDIDATE, code)
    donor = donor_contract()
    decisions = _fields(context["conditional_decisions"], ("time_geology_transfer", donor.decision_key), code)
    require((context["case_id"], context["regime_cell"]) == (CASE, REGIME)
            and all(map(_pin, (*candidate.values(), *(context[key] for key in _CONTEXT_PINS))))
            and decisions["time_geology_transfer"] in ("OPEN", "REJECTED")
            and decisions[donor.decision_key] in ("WITHIN_TOLERANCE", "OUTSIDE_TOLERANCE", "UNRESOLVED")
            and type(context["evidence_available_at"]) is int and context["evidence_available_at"] > 0, code)
    declarations = _PROFILES[format_id].declarations
    claims = _fields(document["claims"], declarations, code)
    statements = _fields(document["statements"], declarations, code)
    premises = _fields(document["remaining_premises"], declarations, code)
    upstream = _fields(document["upstream"], UPSTREAM, code)
    _fields(document["upstream_artifacts"], UPSTREAM, code)
    for role, declaration in declarations.items():
        claim = _fields(claims[role], ("declaration", "statement_sha256"), code)
        require(claim["declaration"] == declaration and _pin(claim["statement_sha256"])
                and type(premises[role]) is list and bool(premises[role])
                and all(type(item) is str and item.strip() for item in premises[role])
                and type(statements[role]) is dict, code, role)
    require(len({row["statement_sha256"] for row in claims.values()}) == len(claims), code)
    for task in UPSTREAM:
        require(all(map(_pin, _fields(upstream[task], _UPSTREAM_PINS, code).values())), code, task)
    return document


def _published_scope(publication, context):
    code = _CODE + "_PUBLICATION"
    require((publication.get("format"), publication.get("task_id"), publication.get("status"))
            == (PUBLICATION, "L-TIME-GEOLOGY-INPUTS", "ORIGINALS_PUBLISHED_AWAITING_GEOLEAN")
            and all(publication[key] == context[key] for key in ("candidate", "case_id", "regime_cell", "proof_request_sha256"))
            and publication["evaluated_at"] == context["evidence_available_at"]
            and publication["conditional_link_status"] == context["conditional_decisions"]["time_geology_transfer"], code)
    donor = donor_contract()
    donors, receivers = [], {}
    for task, row in publication["endpoints"].items():
        if row["role"] == "upstream":
            require((task, row["case_id"]) == (donor.task, donor.case), code)
            donors.append(row[donor.endpoint_key])
        else:
            require(row["role"] == "downstream", code)
            receivers[task] = {"case_id": row["case_id"], "regime_cell": row["regime_cell"], "inputs": row["input_sha256s"]}
    require(len(donors) == 1 and len(receivers) == 6
            and donors[0][donor.status_key] == context["conditional_decisions"][donor.decision_key], code)
    original_roles = {
        "publication_sha256": context["publication_sha256"], "link_map_sha256": publication["map_sha256"],
        "transfer_request_sha256": publication["w52"]["request_sha256"],
        "receiver_registration_sha256": publication["transfer"]["receiver_registration_sha256"],
        "fit_forecast_sha256": donors[0]["fit_forecast_sha256"], "receivers": receivers,
    }
    scope = {"originals": original_roles, "transfer": publication["transfer"], "endpoints": publication["endpoints"]}
    return scope, original_roles


def _stage_inputs(root, request, environment):
    code = _CODE + "_ORIGINALS"
    profile = _PROFILES[request["format"]]
    context = request["context"]
    inputs = _fields(request["inputs"], (
        "publication", "proof_request", "endpoint_report", "regime_root", "proof_environment", "import_inventory", "fixture",
    ), code)
    specs = {
        "publication": (f"publication/{MANIFEST}", context["publication_sha256"], _META.bytes),
        "proof_request": ("publication/objects/" + context["proof_request_sha256"][7:], context["proof_request_sha256"], _META.bytes),
        "endpoint_report": ("endpoint-report.json", context["endpoint_report_sha256"], _META.bytes),
        "regime_root": ("regime-root.json", context["regime_root_sha256"], _META.bytes),
        "proof_environment": ("proof-environment.json", request["proof_environment_sha256"], MAX_MANIFEST),
        "import_inventory": ("import-inventory.json", request["import_inventory_sha256"], _META.bytes),
        "fixture": ("fixture.json", None, _META.bytes),
    }
    paths, raws = {}, {}
    for role, (relative, pin, limit) in specs.items():
        paths[role] = _reference(root, inputs[role], relative, pin, code)
        raws[role] = _load(paths[role], pin=inputs[role]["sha256"], limit=limit, code=code)
    _reference(environment, request["compiler"], "toolchain/bin/lean", request["compiler_sha256"], code)
    publication = _json(raws["publication"], code)
    scope, originals = _published_scope(publication, context)
    common = {key: context[key] for key in ("publication_sha256", "proof_request_sha256", "case_id", "regime_cell")}
    require(_json(raws["endpoint_report"], code) ==
            {"format": PREFIX + "-endpoint-original/1", **common, "scope": scope}, code)
    require(_json(raws["regime_root"], code) ==
            {"format": PREFIX + "-regime-root/1", **{k: v for k, v in context.items() if k != "regime_root_sha256"},
             "scope": scope}, code)
    require(_json(raws["fixture"], code) ==
            {"format": f"{PREFIX}-fixture/{profile.version}", "task_id": TASK, "context": context, "claims": request["claims"],
             "originals": originals, "required_upstream_tasks": list(UPSTREAM)}, code)
    proof_request = decode(raws["proof_request"], _META)
    require(type(proof_request) is dict and proof_request.get("task_id") == "PROOF-REQUEST-L-TIME-GEOLOGY"
            and proof_request.get("wire", {}).get("chronology_link", {}).get("link_map_sha256") == originals["link_map_sha256"],
            code)
    for role, declaration in profile.declarations.items():
        claim = request["claims"][role]
        path = _reference(root, request["statements"][role], "statements/" + role, claim["statement_sha256"], code)
        statement = _json(_load(path, pin=claim["statement_sha256"], code=code), code)
        premises = statement.get("remaining_premises")
        require(type(premises) is list and bool(premises) and all(type(item) is str and item in request["remaining_premises"][role]
                    for item in premises), code, role)
        require(statement == {**context, "format": f"{PREFIX}-claim-original/{profile.version}", "role": role,
                              "declaration": declaration, "obligation": profile.obligations[role],
                              "originals": originals, "remaining_premises": premises}, code, role)
    for task in UPSTREAM:
        refs = _fields(request["upstream_artifacts"][task], _UPSTREAM_PINS, code)
        for role in _UPSTREAM_PINS:
            pin = request["upstream"][task][role]
            path = _reference(root, refs[role], f"upstream/{task}/{role}", pin, code)
            _load(path, pin=pin, limit=_MAX_ORIGINAL, code=code)
    return paths


def replay(request_path, output, environment_root):
    """Generate fresh proof bytes and return the exact installed-consumer report."""
    deadline = monotonic() + _TIMEOUT
    incoming = Path(request_path)
    request_path = incoming.parent.resolve(strict=True) / incoming.name
    raw = _load(request_path)
    selected = _request(raw)
    profile = _PROFILES[selected["format"]]
    root = request_path.parent
    environment = Path(environment_root).resolve(strict=True)
    output = Path(output)
    output = output.parent.resolve(strict=True) / output.name
    code = _CODE + "_OUTPUT"
    require(output.is_dir() and not output.is_symlink() and not any(output.iterdir())
            and not output.is_relative_to(environment), code)
    paths = _stage_inputs(root, selected, environment)
    compiler = {
        "compiler_sha256": selected["compiler_sha256"],
        "proof_environment": selected["inputs"]["proof_environment"], "import_inventory": selected["inputs"]["import_inventory"],
        "audit_declarations": list(profile.declarations.values()),
    }
    publication = selected["context"]["publication_sha256"]
    source = profile.render(paths["publication"].parent, publication)["Proof.lean"]
    with TemporaryDirectory(prefix=".time-geology-replay-", dir=output.parent) as scratch:
        scratch = Path(scratch)
        path = scratch / "Proof.lean"
        path.write_bytes(source)
        compiled, log = compile_approved(
            compiler, paths, environment, path, source, imports_format=profile.imports_format,
            deadline=deadline, diagnostic=_CODE,
        )
        require(_load(request_path) == raw and _stage_inputs(root, selected, environment) == paths
                and profile.render(paths["publication"].parent, publication)["Proof.lean"] == source,
                _CODE + "_ORIGINALS_CHANGED")
        audited = audit(log.decode("utf-8"), profile.declarations.values())
        report = {
            "format": profile.report_format, "task_id": TASK, "status": "COMPLETED", "exit_code": 0,
            "request_sha256": raw_digest(raw), "context": selected["context"],
            **{field: selected[field] for field in _SIGNED},
            "proof_source_sha256": raw_digest(source), "proof_object_sha256": raw_digest(compiled),
            "axiom_log_sha256": raw_digest(log),
            "named_axiom_audits": {role: {"declaration": declaration, **audited[declaration]}
                                  for role, declaration in profile.declarations.items()},
        }
        payloads = {"proof.lean": source, "proof.olean": compiled, "axioms.log": log,
                    "report.json": canonical(report, _META)}
        result = scratch / "result"
        result.mkdir(mode=0o700)
        for name, payload in payloads.items():
            (result / name).write_bytes(payload)
        require(not output.is_symlink() and output.is_dir() and not any(output.iterdir()), code)
        result.rename(output)
    return report


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--output-directory", type=Path, required=True)
    parser.add_argument("--proof-environment", type=Path, required=True)
    args = parser.parse_args(argv)
    try:
        replay(args.request, args.output_directory, args.proof_environment)
    except (OSError, ValueError, VerificationError, KeyError, TypeError, subprocess.SubprocessError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
