#!/usr/bin/env python3
"""Stage the selected Oil R04 produced-water publication for GeoLean."""

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import require
from tools.oil_publication_archive import stage_cli
from tools.prepare_scicert_oil_r02_publication import _fields, _index, _object_path, _original_ref, _pin


MANIFEST = "oil-r04-originals.json"
PROOF_SOURCE = "OilR04Original.lean"
PREPARATION = "geolean-oil-r04-original-proof-preparation/1"
FORMAT = "scicert-oil-r04-produced-water-originals-publication/1"
SELECTION = "scicert-oil-r04-produced-water-publication-selection/1"
BIND_TASK = "GL-PILOT-OIL-R04-BIND-REQUEST"
REQUEST_TASK = "PROOF-REQUEST-PILOT-OIL-R04"
WITNESS_TASK = "PILOT-OIL-R04-WITNESS"
FORMAL_TASK = "GL-PILOT-OIL-R04-HANDOFF"
INTAKE_TASK = "GEOLEAN-IN-PILOT-OIL-R04"
METHOD = "GeoLean.Oil.R04.ProducedWaterCarbonSource"
LAW = "GeoLean.Oil.R04.ProducedWaterCarbon"
NAMESPACE = "GeoLean.SciCertOilR04"
DECLARATIONS = (NAMESPACE + ".exact_original_projection", METHOD + ".replay_eq_some",
                METHOD + ".receiver_projection_on_discharge", *(LAW + "." + name for name in (
                    "positive_carrier_recovers_load", "zero_carrier_zero_load", "lane_load_enclosed",
                    "residual_enclosed", "internal_exchange_cancels", "within_maximum_sound", "outside_maximum_sound",
                )))
_CODE = "OIL_R04_SCICERT_ORIGINALS"
_REGIME = "reactive_mechanical_and_water_carbon_consequences"
_UPSTREAM = ("GL-W38-PIL01", "GL-W48-PIL01", "GL-W51-PIL01")
_MODEL_ROLES = ("model", "calibration", "trace")
_WITNESS = ("proof_request", "registration", *_MODEL_ROLES, "projection")
_ROLES = (*_WITNESS, "producer_selection", "projection_source")
_SUPPORT = ("scope", "window_s", "carbon_basis")
_CARBON_BASIS = "kg-inorganic-elemental-C"
_CHECKS = ("balance", "discharged", "vented")
_FLAGS = ("original_execution_established", "native_kernel_checked", "field_authority_established",
          "independent_reference_established", "physical_qualification_established")
_WIRE = {"selected_registration": "scicert-oil-r04-produced-water-registration/1",
         "original_trace": "scicert-oil-r04-produced-water-trace/1", "result": "scicert-oil-r04-produced-water-carbon/1"}
_SOURCE = "examples/pilots/oil/delivery/produced_water_carbon_r04.py"
_DECLARATION = _SOURCE.removesuffix(".py").replace("/", ".") + ".evaluate_produced_water_carbon"
_DECISIONS = {"WITHIN_TOLERANCE": ".within", "OUTSIDE_TOLERANCE": ".outside", "UNRESOLVED": ".unresolved"}
_META = Limits(bytes=65_536, depth=12, nodes=8192)
_ORIGINAL = Limits(bytes=1_048_576, depth=16, nodes=16_000, string_chars=32_768)


def _manifest(raw, publication, request, candidate, selection):
    code = _CODE + "_MANIFEST"
    pins = (publication, request, candidate, selection)
    require(all(map(_pin, pins)) and len(set(pins)) == len(pins) and type(raw) is bytes
            and 0 < len(raw) <= _META.bytes and raw_digest(raw) == publication, code)
    record = _fields(decode(raw, _META), (
        "format", "status", "case_id", "regime", "task_id", "proof_request_task", "formal_handoff", "formal_intake",
        "required_upstream_handoffs", "candidate_sha256", "selection_sha256", *_SUPPORT,
        "checks", "decision", "declared_target_sha256", "roles", *_FLAGS,
    ), code)
    require(canonical(record, _META) == raw and (
        record["format"], record["status"], record["case_id"], record["regime"], record["task_id"],
        record["proof_request_task"], record["formal_handoff"], record["formal_intake"],
        record["candidate_sha256"], record["selection_sha256"], record["carbon_basis"],
    ) == (FORMAT, "ORIGINALS_PREPARED", "OIL", _REGIME, WITNESS_TASK, REQUEST_TASK, FORMAL_TASK, INTAKE_TASK,
          candidate, selection, _CARBON_BASIS)
        and record["required_upstream_handoffs"] == [task + "-HANDOFF" for task in _UPSTREAM]
        and all(record[flag] is False for flag in _FLAGS), code)
    roles = _fields(record["roles"], _ROLES, code + "_ROLES")
    for role, entry in roles.items():
        _fields(entry, ("bytes", "sha256"), code + "_ROLES")
        maximum = _ORIGINAL.bytes if role in (*_MODEL_ROLES, "projection") else _META.bytes
        require(_pin(entry["sha256"]) and type(entry["bytes"]) is int and 0 < entry["bytes"] <= maximum,
                code + "_ROLES", role)
    digests = {entry["sha256"] for entry in roles.values()}
    require(len(digests) == len(roles) and {publication, candidate}.isdisjoint(digests)
            and roles["proof_request"]["sha256"] == request and roles["producer_selection"]["sha256"] == selection,
            code + "_ROLES")
    return record


def _check_selection(raw, manifest, publication):
    code = _CODE + "_SELECTION"
    roles = manifest["roles"]
    selection = _fields(decode(raw, _META), ("format", "candidate_sha256", "originals", "withheld_originals"), code)
    chosen = _fields(selection["originals"], _WITNESS, code)
    withheld = selection["withheld_originals"]
    require(selection["format"] == SELECTION and selection["candidate_sha256"] == manifest["candidate_sha256"]
            and type(withheld) is list and len(withheld) <= 64, code)
    refs = [_original_ref(ref, code) for ref in (*chosen.values(), *withheld)]
    require(len({ref["path"].casefold() for ref in refs}) == len({ref["sha256"] for ref in refs}) == len(refs)
            and all(chosen[role]["sha256"] == roles[role]["sha256"] for role in chosen)
            and {ref["sha256"] for ref in withheld}.isdisjoint(
                {publication, manifest["candidate_sha256"], *(entry["sha256"] for entry in roles.values())}), code)


def _check_request(raw, manifest):
    code = _CODE + "_REQUEST"
    request = decode(raw, _META)
    require(type(request) is dict and (
        request.get("format"), request.get("task_id"), request.get("case"), request.get("regime_cell"),
        request.get("interface"), request.get("requested_handoff"), request.get("scicert_intake_task"),
        request.get("wire_formats"),
    ) == ("scicert-formal-proof-request/1", REQUEST_TASK, "OIL", _REGIME, "PILOT-OIL-R04", FORMAL_TASK,
          INTAKE_TASK, _WIRE), code)
    scope, publisher, upstream, builder = (request.get(key) for key in (
        "scope", "publication", "upstream_receipts", "source_builder",
    ))
    roles = manifest["roles"]
    target = manifest["declared_target_sha256"]
    require(type(scope) is dict and scope.get("adopted_model_sha256") in (None, roles["model"]["sha256"])
            and scope.get("adopted_target_sha256") == target and (target is None or _pin(target))
            and type(publisher) is dict and publisher.get("task") == WITNESS_TASK
            and type(upstream) is list
            and all(type(row) is dict and row.keys() == {"producer", "role"} and type(row["role"]) is str
                    and row["role"] for row in upstream)
            and tuple(row["producer"] for row in upstream) == _UPSTREAM, code)
    require(type(builder) is dict and builder.get("declaration") == _DECLARATION, code + "_SOURCE")
    source = builder.get("source")
    require(type(source) is dict and source.get("path") == _SOURCE and type(source.get("bytes")) is int
            and all(source.get(key) == value for key, value in roles["projection_source"].items()), code + "_SOURCE")


def _lean_source(manifest, publication):
    pins = {role: entry["sha256"] for role, entry in manifest["roles"].items()}
    documents = ",\n   ".join(f'bytes (include_str "{_object_path(pins[role])}")'
                              for role in ("registration", "trace", "projection"))
    checks = _fields(manifest["checks"], _CHECKS, _CODE + "_DECISIONS")
    verdicts = [manifest["decision"]]
    for role in _CHECKS:
        keys = ("decision", "residual_kg_c", "absolute_tolerance_kg_c") if role == "balance" else ("decision", "maximum_kg_c")
        verdicts.append(_fields(checks[role], keys, _CODE + "_DECISIONS")["decision"])
    require(all(type(value) is str and value in _DECISIONS for value in verdicts), _CODE + "_DECISIONS")
    rendered = ", ".join(_DECISIONS[decision] for decision in verdicts)
    audits = "\n".join(f"#print axioms {declaration}" for declaration in DECLARATIONS)
    return f'''import {METHOD}
import GeoLean.Language.V1.Parser

namespace {NAMESPACE}
open {METHOD}

/- Publication {publication}
   Proof request {pins["proof_request"]}
   Candidate {manifest["candidate_sha256"]}
   Producer selection {pins["producer_selection"]} -/
set_option maxRecDepth 40000
set_option maxHeartbeats 16000000

private def bytes := GeoLean.Language.V1.Parser.utf8Bytes
private def documents : Documents :=
  ⟨{documents}⟩
private def selected : Selection :=
  ⟨"{pins["registration"]}", ⟨"{pins["model"]}", "{pins["calibration"]}", "{pins["trace"]}"⟩⟩

-- Keep the failed-byte verdict independent of elaborator reduction diagnostics.
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
theorem exact_original_projection :
    (replay selected documents).map (fun checked => (
      checked.result.decision, checked.result.balanceDecision,
      checked.result.dischargeDecision, checked.result.ventDecision)) =
      some ({rendered}) := by
  try decide +kernel
  all_goals fail "Oil R04 original projection replay rejected"

{audits}
end {NAMESPACE}
'''.encode("utf-8")


def prepare(raw, *, expected_publication, expected_request, expected_candidate, expected_selection, original):
    """Stage the exact publication and original-wire theorem without claiming a replay."""
    manifest = _manifest(raw, expected_publication, expected_request, expected_candidate, expected_selection)
    roles = manifest["roles"]

    def reopen(role):
        entry = roles[role]
        data = original(entry["sha256"], entry["bytes"])
        require(type(data) is bytes and _index(data) == entry, _CODE + "_ORIGINAL", role)
        return data

    files = {"producer_selection": reopen("producer_selection")}
    _check_selection(files["producer_selection"], manifest, expected_publication)
    files["proof_request"] = reopen("proof_request")
    _check_request(files["proof_request"], manifest)
    files["registration"] = reopen("registration")
    registered = decode(files["registration"], _META)
    pins = {role: roles[role]["sha256"] for role in _MODEL_ROLES}
    require(type(registered) is dict and registered.get("format") == _WIRE["selected_registration"]
            and registered.get("originals") == pins and all(registered.get(key) == manifest[key] for key in _SUPPORT),
            _CODE + "_REGISTRATION")
    files["projection"] = reopen("projection")
    projection = decode(files["projection"], _ORIGINAL)
    require(type(projection) is dict and projection.get("format") == _WIRE["result"]
            and projection.get("registration_sha256") == roles["registration"]["sha256"]
            and projection.get("originals") == pins
            and all(projection.get(key) == manifest[key] for key in (*_SUPPORT, "checks", "decision"))
            and projection.get("native_kernel_checked") is projection.get("physical_qualification_established") is False,
            _CODE + "_PROJECTION")
    source = _lean_source(manifest, expected_publication)
    files.update({role: reopen(role) for role in roles if role not in files})
    report = {
        "format": PREPARATION, "status": "PROOF_SOURCE_PREPARED", "task_id": BIND_TASK,
        "publication_sha256": expected_publication, "request_sha256": expected_request,
        "candidate_sha256": expected_candidate, "selection_sha256": expected_selection,
        "proof_source": {"path": PROOF_SOURCE, **_index(source)}, "originals": roles,
        **{key: manifest[key] for key in (*_SUPPORT, "declared_target_sha256", "checks", "decision",
                                          "required_upstream_handoffs")},
        "audit_declarations": list(DECLARATIONS), "kernel_checked": False,
        **{flag: False for flag in _FLAGS if flag != "native_kernel_checked"},
    }
    return report, source, {roles[role]["sha256"]: data for role, data in files.items()}


def main(argv=None):
    return stage_cli(argv, description=__doc__, manifest_name=MANIFEST, read_manifest=_manifest, prepare=prepare,
                     proof_name=PROOF_SOURCE, limits=_META, diagnostic=_CODE)


if __name__ == "__main__":
    raise SystemExit(main())
