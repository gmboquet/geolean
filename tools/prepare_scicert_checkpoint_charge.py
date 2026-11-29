#!/usr/bin/env python3
"""Stage verifier-owned W49 checkpoint-charge evidence from a selected publication."""

import argparse
from fractions import Fraction
from pathlib import Path
import re
from tempfile import TemporaryDirectory

from geolean.core.budget import Limits
from geolean.core.codec import canonical, decode, raw_digest
from geolean.core.errors import VerificationError, require


MANIFEST = "w49-checkpoint-charge-proof-inputs.json"
FORMAT = "scicert-w49-checkpoint-charge-proof-inputs/1"
PREPARATION = "geolean-w49-checkpoint-charge-preparation/1"
PRODUCER = "GL-W49-A04-HANDOFF"
INTAKE = "GEOLEAN-IN-W49-A04"
THEOREM = "GeoLean.RecordedRun.checkpoint_replays_preserve_declared_charge"
METHOD = "GeoLean.Statistics.CheckpointChargePublication"
_NAMESPACE = "GeoLean.SciCertCheckpointCharge"
DECLARATIONS = tuple(_NAMESPACE + "." + name for name in (
    "selected_originals", "exact_original_charge_projection", "original_replays_preserve_declared_charge",
))
_ROLE_NAMES = ("selection", "request", "issued_report", "issued_capture", "declined_report", "declined_capture",
               "host_preparation", "proof_source")
_PREPARATION_FIELDS = (
    "format", "status", "scope", "request_sha256", "reports", "risk_journal_head", "w49_attempts",
    "ordered_reservations", "charged_risk", "conditional_family_limit", "formal_intake", "producer",
    "required_theorem", "remaining_premises", "kernel_checked", "global_hidden_study_completeness",
    "promotion_authorized", "selection_sha256", "trust_snapshot_sha256",
)
_CANDIDATE_KEYS = ("source_digest", "build_digest", "registry_digest")
_WIRE_LIMITS = ("bytes", "depth", "nodes", "stringChars")
_DISPOSITIONS = {
    "reserved": "reserved", "completed": "completed", "failed": "failed", "rolled_back": "rolledBack",
    "withdrawn": "withdrawn", "withheld": "withheld",
}
LIMITS = Limits()
_CODE = "W49_CHECKPOINT_CHARGE_ORIGINAL"
_DIGEST = re.compile(r"sha256:[0-9a-f]{64}")
_RATIONAL = re.compile(r"(?:0|-?[1-9][0-9]*)/[1-9][0-9]*")


def _pin(value):
    return type(value) is str and _DIGEST.fullmatch(value) is not None


def _fields(value, keys, code):
    require(type(value) is dict and value.keys() == set(keys), _CODE + code)
    return value


def _reference(value, code):
    value = _fields(value, ("sha256", "bytes"), code)
    require(_pin(value["sha256"]) and type(value["bytes"]) is int and 0 < value["bytes"] < 2**63, _CODE + code)
    return value


def _rational(text):
    require(type(text) is str and len(text) <= 157 and _RATIONAL.fullmatch(text) is not None, _CODE + "_RISK")
    value = Fraction(text)
    require(f"{value.numerator}/{value.denominator}" == text
            and max(value.numerator.bit_length(), value.denominator.bit_length()) <= 256, _CODE + "_RISK")
    return value


def _read(path, maximum):
    require(path.resolve(strict=True) == path and path.is_file(), _CODE + "_PATH", str(path))
    with path.open("rb") as stream:
        raw = stream.read(maximum + 1)
    require(0 < len(raw) <= maximum, _CODE + "_LENGTH", str(path))
    return raw


def _wire_limits(value, documents):
    limits = _fields(value, _WIRE_LIMITS, "_LIMITS")
    ceilings = (LIMITS.bytes, LIMITS.depth, LIMITS.nodes, LIMITS.string_chars)
    require(all(type(limits[key]) is int and 0 < limits[key] <= ceiling
                for key, ceiling in zip(_WIRE_LIMITS, ceilings, strict=True))
            and all(len(documents[role]) <= limits["bytes"] for role in ("request", "issued_report", "declined_report")),
            _CODE + "_LIMITS")
    return limits


def _archive(manifest, original):
    roles = _fields(manifest["roles"], _ROLE_NAMES, "_ROLES")
    require(all(map(_pin, roles.values())) and len(set(roles.values())) == len(roles), _CODE + "_ROLES")
    files = _fields(manifest["files"], roles.values(), "_FILES")
    unused, documents = LIMITS.bytes, {}
    for role, pin in roles.items():
        ref = _fields(files[pin], ("path", "bytes", "sha256"), "_FILE")
        size = ref["bytes"]
        require((ref["path"], ref["sha256"]) == ("objects/" + pin[7:], pin)
                and type(size) is int and 0 < size <= unused, _CODE + "_FILE", role)
        raw = original(pin, size)
        require(type(raw) is bytes and len(raw) == size and raw_digest(raw) == pin, _CODE + "_DIGEST", role)
        documents[role] = raw
        unused -= size
    return roles, documents


def _projection(roles, documents):
    selection = _fields(decode(documents["selection"], LIMITS), ("format", "request", "issued", "declined"), "_SELECTION")
    require(selection["format"] == "scicert-w49-checkpoint-charge-selection/1"
            and selection["request"] == roles["request"], _CODE + "_SELECTION")
    prepared = _fields(decode(documents["host_preparation"], LIMITS), _PREPARATION_FIELDS, "_PREPARATION")
    require((prepared["format"], prepared["status"], prepared["scope"], prepared["request_sha256"],
             prepared["selection_sha256"], prepared["producer"], prepared["formal_intake"], prepared["required_theorem"])
            == ("scicert-w49-selected-checkpoint-charge-preparation/1", "OPEN", "DECLARED_SCOPE_ONLY", roles["request"],
                roles["selection"], PRODUCER, INTAKE, THEOREM)
            and all(prepared[key] is False for key in ("kernel_checked", "global_hidden_study_completeness",
                                                       "promotion_authorized"))
            and type(prepared["remaining_premises"]) is list
            and all(type(line) is str for line in prepared["remaining_premises"])
            and all(map(_pin, (prepared["risk_journal_head"], prepared["trust_snapshot_sha256"]))),
            _CODE + "_PREPARATION")
    request = _fields(decode(documents["request"], LIMITS), ("format", "journal"), "_REQUEST")
    require(request["format"] == "geolean-checkpoint-campaign-request/1", _CODE + "_REQUEST")
    ordered = prepared["ordered_reservations"]
    require(type(ordered) is list and ordered, _CODE + "_RESERVATIONS")
    for row in ordered:
        _fields(row, ("reservation", "disposition"), "_RESERVATIONS")
        _reference(row["reservation"], "_RESERVATIONS")
        require(type(row["disposition"]) is str and row["disposition"] in _DISPOSITIONS, _CODE + "_RESERVATIONS")
    charged, family_limit = (_rational(prepared[name]) for name in ("charged_risk", "conditional_family_limit"))
    require(0 <= charged <= family_limit <= 1, _CODE + "_RISK")

    reports, shared = [], []
    for scope in ("issued", "declined"):
        report_pin, capture_pin = (roles[scope + suffix] for suffix in ("_report", "_capture"))
        require(selection[scope] == {"report": report_pin, "capture": capture_pin}, _CODE + "_SELECTION", scope)
        report = _fields(decode(documents[scope + "_report"], LIMITS), (
            "format", "journal", "receipts", "charged_risk", "conditional_family_limit", "issued",
        ), "_REPORT")
        require(report["format"] == "geolean-checkpoint-campaign-report/1"
                and canonical(report["journal"], LIMITS) == canonical(request["journal"], LIMITS)
                and report["charged_risk"] == prepared["charged_risk"]
                and report["conditional_family_limit"] == prepared["conditional_family_limit"], _CODE + "_REPORT", scope)
        require(type(report["receipts"]) is list, _CODE + "_RESERVATIONS", scope)
        rows = []
        for receipt in report["receipts"]:
            _fields(receipt, ("reservation", "disposition", "outcome_original"), "_RESERVATIONS")
            rows.append({key: receipt[key] for key in ("reservation", "disposition")})
        require(canonical(rows, LIMITS) == canonical(ordered, LIMITS), _CODE + "_RESERVATIONS", scope)
        if scope == "issued":
            issued = _reference(report["issued"], "_ISSUANCE")
            require({"reservation": issued, "disposition": "completed"} in ordered, _CODE + "_ISSUANCE", scope)
        else:
            require(report["issued"] is None, _CODE + "_ISSUANCE", scope)
        reports.append({"report_sha256": report_pin, "capture_sha256": capture_pin, "issued_reservation": report["issued"]})
        capture = _fields(decode(documents[scope + "_capture"], LIMITS), (
            "format", "request_sha256", "report_sha256", "registry", "risk_head", "attempts",
        ), "_CAPTURE")
        require((capture["format"], capture["request_sha256"], capture["report_sha256"], capture["risk_head"])
                == ("scicert-w49-checkpoint-capture/1", roles["request"], report_pin, prepared["risk_journal_head"])
                and _pin(capture["registry"]), _CODE + "_CAPTURE", scope)
        shared.append([capture["registry"], capture["attempts"]])
    require(canonical(reports, LIMITS) == canonical(prepared["reports"], LIMITS)
            and canonical(shared[0], LIMITS) == canonical(shared[1], LIMITS),
            _CODE + "_CAPTURE_PAIR")

    registry, attempts = shared[0]
    campaigns = request["journal"].get("campaigns") if type(request["journal"]) is dict else None
    require(type(campaigns) is list and all(type(campaign) is dict and type(campaign.get("reservations")) is list
                                          for campaign in campaigns), _CODE + "_REQUEST")
    registered = [row for campaign in campaigns for row in campaign["reservations"]]
    prepared_attempts = prepared["w49_attempts"]
    require(type(attempts) is list and type(prepared_attempts) is list
            and len(attempts) == len(prepared_attempts) == len(ordered) == len(registered), _CODE + "_ATTEMPTS")
    for row, attempt, reviewed, reservation in zip(ordered, attempts, prepared_attempts, registered, strict=True):
        attempt = _fields(attempt, ("reservation", "lineage_head", "first_exposure_sequence"), "_ATTEMPTS")
        reviewed = _fields(reviewed, ("reservation", "protocol", "lineage_head", "exposures", "disposition",
                                      "decision_report"), "_ATTEMPTS")
        sequence = attempt["first_exposure_sequence"]
        require(type(reservation) is dict and "first_exposure" in reservation
                and canonical(sequence, LIMITS) == canonical(reservation["first_exposure"], LIMITS)
                and all(_reference(item, "_ATTEMPTS") == row["reservation"] for item in (
                    attempt["reservation"], reviewed["reservation"], reservation.get("original"),
                ))
                and reviewed["disposition"] == row["disposition"] == reservation.get("disposition")
                and _pin(attempt["lineage_head"]) and attempt["lineage_head"] == reviewed["lineage_head"]
                and _pin(reviewed["protocol"]) and type(reviewed["exposures"]) is list
                and all(map(_pin, reviewed["exposures"]))
                and (reviewed["decision_report"] is None or _pin(reviewed["decision_report"])),
                _CODE + "_ATTEMPTS")
    return prepared, issued, registry


def _lean_index(value):
    ref = _reference(value, "_SOURCE_INDEX")
    return f'⟨"{ref["sha256"]}", {ref["bytes"]}⟩'


def _lean_rational(text):
    value = _rational(text)
    return f"({value.numerator} / {value.denominator})"


def _lean_natural(value):
    require(type(value) is int and 0 <= value < 2**63, _CODE + "_NATURAL")
    return str(value)


def _lean_optional(value, item):
    return "none" if value is None else f"(some {item(value)})"


def _lean_list(values, item):
    require(type(values) is list, _CODE + "_LIST")
    return "[" + ", ".join(map(item, values)) + "]"


def _lean_indices(values):
    return _lean_list(values, _lean_index)


def _lean_disposition(value):
    require(type(value) is str and value in _DISPOSITIONS, _CODE + "_DISPOSITION")
    return "." + _DISPOSITIONS[value]


def _lean_record(value, **fields):
    record = _fields(value, fields, "_JOURNAL_FIELDS")
    return "⟨" + ",\n  ".join(render(record[name]) for name, render in fields.items()) + "⟩"


def _lean_support(value):
    return _lean_record(value, footprint=_lean_index, time_window=_lean_index,
                        event=_lean_index, instrument=_lean_index)


def _lean_block(value):
    return _lean_record(value, original=_lean_index, dependence=_lean_index,
                        support=_lean_support, observations=_lean_indices)


def _lean_roster(value):
    return _lean_record(value, original=_lean_index, development=_lean_indices,
                        protected_blocks=lambda rows: _lean_list(rows, _lean_block))


def _lean_comparison(value):
    return _lean_record(value, original=_lean_index, prompt=_lean_index, baseline_checkpoint=_lean_index,
                        candidate_checkpoint=_lean_index, task_family=_lean_index, source_family=_lean_index,
                        generation=_lean_index, evaluation_rule=_lean_index, prior_history_validity=_lean_index)


def _lean_reservation(value):
    return _lean_record(value, original=_lean_index, comparison=_lean_comparison, ordinal=_lean_natural,
                        blocks=_lean_indices, frozen_at=_lean_natural, reserved_at=_lean_natural,
                        first_exposure=lambda sequence: _lean_optional(sequence, _lean_natural),
                        disposition=_lean_disposition, reserved_risk=_lean_rational)


def _lean_campaign(value):
    return _lean_record(value, original=_lean_index, protocol=_lean_index, weight=_lean_rational,
                        reservations=lambda rows: _lean_list(rows, _lean_reservation))


def _lean_journal(value):
    return _lean_record(value, family=_lean_index, law=_lean_index, selection_rule=_lean_index,
                        roster=_lean_roster, maximum_risk=_lean_rational,
                        campaigns=lambda rows: _lean_list(rows, _lean_campaign))


def _lean_receipt(value):
    return _lean_record(value, reservation=_lean_index, disposition=_lean_disposition,
                        outcome_original=_lean_index)


def _lean_report(value):
    # The shared journal term is admitted independently against each original.
    report = {key: item for key, item in value.items() if key != "format"}
    return _lean_record(report, journal=lambda _: "journal",
                        receipts=lambda rows: _lean_list(rows, _lean_receipt),
                        charged_risk=_lean_rational, conditional_family_limit=_lean_rational,
                        issued=lambda selected: _lean_optional(selected, _lean_index))


def _source(roles, limits, prepared, issued, documents):
    fields = ", ".join(f"{name} := {limits[name]}" for name in _WIRE_LIMITS)
    rows = ",\n".join(f"  ({_lean_index(row['reservation'])}, {_lean_disposition(row['disposition'])})"
                       for row in prepared["ordered_reservations"])
    journal = _lean_journal(decode(documents["request"], LIMITS)["journal"])
    issuing = _lean_report(decode(documents["issued_report"], LIMITS))
    declining = _lean_report(decode(documents["declined_report"], LIMITS))
    return f'''import {METHOD}
import GeoLean.Language.V1.Parser

namespace {_NAMESPACE}
open {METHOD} GeoLean.Statistics.CheckpointCampaign GeoLean.Statistics.CheckpointCampaignSource

set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def bytes := GeoLean.Language.V1.Parser.utf8Bytes
private def request := bytes (include_str "objects/{roles['request'][7:]}")
private def issuedReport := bytes (include_str "objects/{roles['issued_report'][7:]}")
private def declinedReport := bytes (include_str "objects/{roles['declined_report'][7:]}")
private def limits : Wire.Limits := {{ {fields} }}
private def journal : Declaration := {journal}
private def issuing : Report := {issuing}
private def declining : Report := {declining}
private def ordered : List (General.SourceIndex × Disposition) := [
{rows}
]

private theorem request_decoded :
    Wire.Fields.decodeBytes decodeRequest request limits = some journal := by
  decide +kernel

private theorem issuing_decoded :
    Wire.Fields.decodeBytes decodeReport issuedReport limits = some issuing := by
  decide +kernel

private theorem declining_decoded :
    Wire.Fields.decodeBytes decodeReport declinedReport limits = some declining := by
  decide +kernel

private theorem journal_valid : journal.Valid := by decide +kernel

private def issuingCertificate : OriginalCertificate request issuedReport limits where
  selected := journal
  report := issuing
  original_request := request_decoded
  original_report := issuing_decoded
  exact_journal := rfl
  valid := journal_valid
  exact_receipts := by rfl
  exact_charge := by decide +kernel
  exact_limit := rfl
  completed_issuance := by decide +kernel

private def decliningCertificate : OriginalCertificate request declinedReport limits where
  selected := journal
  report := declining
  original_request := request_decoded
  original_report := declining_decoded
  exact_journal := rfl
  valid := journal_valid
  exact_receipts := by rfl
  exact_charge := by decide +kernel
  exact_limit := rfl
  completed_issuance := True.intro

private def witnessed : Checked request issuedReport declinedReport limits :=
  ⟨issuingCertificate, decliningCertificate, {_lean_index(issued)}, rfl, rfl⟩

def admitted := check request issuedReport declinedReport limits

private theorem admitted_exact : admitted = some witnessed := check_eq_some witnessed

theorem exact_original_charge_projection :
    admitted.map Checked.projection =
      some (ordered, {_lean_rational(prepared['charged_risk'])},
        {_lean_rational(prepared['conditional_family_limit'])}, {_lean_index(issued)}) := by
  rw [admitted_exact]
  rfl

theorem selected_originals : admitted.isSome = true := by
  rw [admitted_exact]
  rfl

def selected := admitted.get selected_originals

theorem original_replays_preserve_declared_charge : selected.PreservesDeclaredCharge :=
  selected.preserves_declared_charge

#print axioms selected_originals
#print axioms exact_original_charge_projection
#print axioms original_replays_preserve_declared_charge
end {_NAMESPACE}
'''.encode("utf-8")


def prepare(publication_raw, *, expected_publication, expected_selection, expected_candidate, original):
    """Authenticate byte identities and stage the independent exact proof source."""
    candidate = _fields(expected_candidate, _CANDIDATE_KEYS, "_CANDIDATE")
    require(all(map(_pin, (expected_publication, expected_selection, *candidate.values())))
            and raw_digest(publication_raw) == expected_publication, _CODE + "_PIN")
    manifest = _fields(decode(publication_raw, LIMITS), (
        "format", "status", "scope", "candidate", "producer", "formal_intake", "required_theorem",
        "proof_declaration", "wire_limits", "roles", "files", "kernel_checked",
    ), "_MANIFEST")
    require(canonical(manifest, LIMITS) == publication_raw and
            (manifest["format"], manifest["status"], manifest["scope"], manifest["candidate"], manifest["producer"],
             manifest["formal_intake"], manifest["required_theorem"], manifest["proof_declaration"])
            == (FORMAT, "OPEN", "DECLARED_SCOPE_ONLY", candidate, PRODUCER, INTAKE, THEOREM, DECLARATIONS[-1])
            and manifest["kernel_checked"] is False, _CODE + "_MANIFEST")
    roles, documents = _archive(manifest, original)
    require(roles["selection"] == expected_selection and expected_publication not in roles.values(), _CODE + "_SELECTION")
    limits = _wire_limits(manifest["wire_limits"], documents)
    prepared, issued, registry = _projection(roles, documents)
    for role in ("request", "issued_report", "declined_report"):
        documents[role].decode("utf-8", errors="strict")
    source = _source(roles, limits, prepared, issued, documents)
    report = {
        "format": PREPARATION, "status": "OWNED_PROOF_SOURCE_PREPARED", "scope": "DECLARED_SCOPE_ONLY",
        "producer": PRODUCER, "formal_intake": INTAKE, "required_theorem": THEOREM, "method": METHOD,
        "native_claims": list(DECLARATIONS), "publication_sha256": expected_publication, "selection_sha256": expected_selection,
        "candidate": candidate, "wire_limits": limits, "publication_roles": roles,
        "published_proof_source_sha256": roles["proof_source"], "owned_proof_source_sha256": raw_digest(source),
        "risk_journal_head": prepared["risk_journal_head"], "risk_registry": registry,
        "trust_snapshot_sha256": prepared["trust_snapshot_sha256"], "reports": prepared["reports"],
        "ordered_reservations": prepared["ordered_reservations"], "charged_risk": prepared["charged_risk"],
        "conditional_family_limit": prepared["conditional_family_limit"],
        "remaining_premises": prepared["remaining_premises"],
        "kernel_checked": False, "global_hidden_study_completeness": False, "promotion_authorized": False,
    }
    return report, source, {roles[role]: raw for role, raw in documents.items()}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--publication", required=True, type=Path)
    for name in ("publication", "selection", "candidate-source", "checker", "registry"):
        parser.add_argument(f"--{name}-sha256", required=True)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args(argv)
    try:
        publication = args.publication.absolute()
        objects = publication.parent / "objects"
        require(publication.name == MANIFEST and objects.is_dir()
                and objects.resolve(strict=True) == objects, _CODE + "_PATH")
        candidate = {
            "source_digest": args.candidate_source_sha256, "build_digest": args.checker_sha256,
            "registry_digest": args.registry_sha256,
        }
        publication_raw = _read(publication, LIMITS.bytes)
        report, source, originals = prepare(
            publication_raw, expected_publication=args.publication_sha256,
            expected_selection=args.selection_sha256, expected_candidate=candidate,
            original=lambda pin, size: _read(objects / pin[7:], size),
        )
        require({path.name for path in objects.iterdir()} == {pin[7:] for pin in originals}, _CODE + "_INVENTORY")
        output = args.output.absolute()
        require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
        output.parent.mkdir(parents=True, exist_ok=True)
        with TemporaryDirectory(prefix=".geolean-w49-charge-", dir=output.parent) as temporary:
            stage = Path(temporary) / "proof"
            (stage / "objects").mkdir(parents=True)
            for pin, raw in originals.items():
                (stage / "objects" / pin[7:]).write_bytes(raw)
            (stage / MANIFEST).write_bytes(publication_raw)
            (stage / "CheckpointCharge.lean").write_bytes(source)
            prepared = canonical(report, LIMITS)
            (stage / "preparation.json").write_bytes(prepared)
            require(not output.exists() and not output.is_symlink(), _CODE + "_OUTPUT")
            stage.rename(output)
        print(raw_digest(prepared))
    except (ArithmeticError, KeyError, OSError, TypeError, ValueError, VerificationError) as error:
        parser.exit(2, f"{error}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
