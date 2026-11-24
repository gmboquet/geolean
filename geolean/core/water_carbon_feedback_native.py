"""Measure approved Water–Carbon files and verify their conditional decision."""

from dataclasses import dataclass
import json
import os
from pathlib import Path
import re
import stat

from .codec import canonical, decode, raw_digest
from .errors import VerificationError, require
from .owned_kernel import check_owned_source


MODULE = "GeoLean.Coupling.WaterCarbonFeedbackClaim"
ROLES = (
    "protocol", "configuration", "model", "baseline_request", "baseline_trajectory",
    "water_request", "water_trajectory", "water_selection", "water_measurement",
    "carbon_request", "carbon_trajectory", "carbon_selection", "carbon_measurement",
    "stock_registration", "stock_candidate", "stock_output",
)
CONTROLS = ("water", "carbon")
METHODS = (
    MODULE + ".Accepted.original_claim",
    MODULE + ".Accepted.rejects_adverse",
    MODULE + ".Accepted.exact",
    MODULE + ".Accepted.fromProjections",
    "GeoLean.Coupling.WaterCarbonFeedbackReplay.Verified.original_roles",
    "GeoLean.Coupling.WaterCarbonFeedbackReplay.Verified.stock_sound",
    "GeoLean.Coupling.WaterCarbonFeedbackReplay.ControlAdmission.exact",
    "GeoLean.Coupling.WaterCarbonFeedbackRuns.kernelSegments_exact",
    "GeoLean.Coupling.WaterCarbonFeedbackRuns.Registered.fromPaths_exact",
    "GeoLean.Coupling.WaterCarbonFeedbackReplay.reportProjectionMatches_exact",
)
DECLARATIONS = (
    "WaterCarbonFeedbackInput.checkedRolePins",
    "WaterCarbonFeedbackInput.checkedInputAdmissions",
    "WaterCarbonFeedbackInput.checkedControlAdmissions",
    "WaterCarbonFeedbackInput.checkedRegisteredAdmission",
    "WaterCarbonFeedbackInput.checkedLedgerAndReport",
    "WaterCarbonFeedbackInput.checkedReportProjections",
    "WaterCarbonFeedbackInput.checkedSummaryAdmission",
    "WaterCarbonFeedbackInput.checkedClaimAdmission",
    "WaterCarbonFeedbackInput.checkedClaim",
)
MAX_ORIGINAL_BYTES = 1_048_576
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_STATUS_LINE = re.compile(r"(?m)^GEOLEAN_WATER_CARBON_STATUS=(WITHIN_TOLERANCE|REJECTED|OPEN)$")
_FIELD_KEYS = {
    "measurement_series_sha256", "measurement_procedure_sha256", "source_original_sha256",
    "field_observer", "shared_calibration_basis",
}


def _fields(value, names, code):
    require(type(value) is dict and value.keys() == set(names), code)
    return value


def _pin(value):
    require(type(value) is str and _PIN.fullmatch(value), "WATER_CARBON_EXPECTED_DIGEST")
    return value


def _approved(raw, limits):
    value = _fields(decode(raw, limits), ("transfer_request_sha256", "originals", "field_approvals"),
                    "WATER_CARBON_APPROVAL")
    require(raw == canonical(value, limits), "WATER_CARBON_APPROVAL_CANONICAL")
    _pin(value["transfer_request_sha256"])
    roster = _fields(value["originals"], ROLES, "WATER_CARBON_ORIGINAL_ROSTER")
    require(len({_pin(pin) for pin in roster.values()}) == len(ROLES), "WATER_CARBON_ORIGINAL_ROSTER")
    fields = _fields(value["field_approvals"], CONTROLS, "WATER_CARBON_FIELD_APPROVAL")
    for axis in CONTROLS:
        field = _fields(fields[axis], _FIELD_KEYS, "WATER_CARBON_FIELD_APPROVAL")
        for key in ("measurement_series_sha256", "measurement_procedure_sha256", "source_original_sha256"):
            _pin(field[key])
        require(type(field["field_observer"]) is str and bool(field["field_observer"]),
                "WATER_CARBON_FIELD_APPROVAL")
        basis = field["shared_calibration_basis"]
        require(type(basis) is dict and all(basis), "WATER_CARBON_FIELD_APPROVAL")
        for pin in basis.values():
            _pin(pin)
    return value


def _read(path, expected, budget):
    cap = min(MAX_ORIGINAL_BYTES, budget.limits.bytes)
    _pin(expected)
    budget.tick()
    try:
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK)
        with os.fdopen(fd, "rb") as stream:
            info = os.fstat(stream.fileno())
            require(stat.S_ISREG(info.st_mode), "WATER_CARBON_INPUT_FILE", path.name)
            require(0 < info.st_size <= cap, "WATER_CARBON_INPUT_BYTES", path.name)
            raw = stream.read(cap + 1)
    except OSError as error:
        raise VerificationError("WATER_CARBON_INPUT_FILE", path.name) from error
    require(0 < len(raw) <= cap, "WATER_CARBON_INPUT_BYTES", path.name)
    require(raw_digest(raw) == expected, "WATER_CARBON_ORIGINAL_IDENTITY", path.name)
    try:
        raw.decode("utf-8", errors="strict")
    except UnicodeError as error:
        raise VerificationError("WATER_CARBON_INPUT_UTF8", path.name) from error
    budget.tick(len(raw))
    return raw


@dataclass(frozen=True)
class SelectedFiles:
    approval: bytes
    originals: tuple[bytes, ...]
    claim: bytes


def read_selected(approval_path, approval_pin, directory, claim_path, claim_pin, *, budget):
    """Read only the fixed role paths and the independently pinned claim."""
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(), "WATER_CARBON_ORIGINAL_DIRECTORY")
    approval = _read(Path(approval_path), approval_pin, budget)
    approved = _approved(approval, budget.limits)
    claim = _read(Path(claim_path), claim_pin, budget)
    originals = []
    remaining_bytes = budget.limits.bytes - len(approval) - len(claim)
    for role in ROLES:
        raw = _read(directory / f"{role}.json", approved["originals"][role], budget)
        remaining_bytes -= len(raw)
        require(remaining_bytes >= 0, "WATER_CARBON_INPUT_BYTES")
        originals.append(raw)
    return SelectedFiles(approval, tuple(originals), claim)


def _control_admission(axis):
    return f"""def {axis}Controls :=
  match fieldExact : {axis}FieldResult with
  | .error _ => none
  | .ok _ => ControlAdmission.fromField (ctx := controlContext approval sources .{axis}) .{axis} fieldExact

def {axis}Trials := {axis}Controls.map fun admitted =>
  (⟨admitted.trial, @ControlAdmission.exact wireLimits approval sources .{axis} admitted⟩ : CheckedTrial .{axis})

def {axis}ControlAdmission : {{ admitted : Bool // {axis}Trials.isSome = admitted }} := by closeAdmission
"""


def _render(selected, budget):
    limits = budget.limits
    approved = _approved(selected.approval, limits)
    pins = approved["originals"]
    observed = dict(zip(ROLES, map(raw_digest, selected.originals), strict=True))
    require(observed == pins, "WATER_CARBON_ORIGINAL_IDENTITY")
    quote = json.dumps

    def run_pin(role):
        return f'⟨{quote(pins[role + "_request"])}, {quote(pins[role + "_trajectory"])}⟩'

    def field_pin(role):
        field = approved["field_approvals"][role]
        values = [
            pins[role + "_selection"], pins[role + "_measurement"], pins["protocol"],
            field["measurement_series_sha256"], field["measurement_procedure_sha256"],
            field["source_original_sha256"], field["field_observer"],
        ]
        entries = field["shared_calibration_basis"].items()
        basis = "[" + ", ".join(f"({quote(name)}, {quote(pin)})" for name, pin in entries) + "]"
        return f"⟨{', '.join(map(quote, values))}, {basis}⟩"

    declarations = [
        f'def {role} : Original := ⟨{quote(observed[role])}, '
        f'(include_str "originals/{role}.json").toUTF8.data.toList⟩'
        for role in ROLES
    ]
    sources = "\n".join(declarations)
    approval_sha256 = quote(raw_digest(selected.approval))
    claim_sha256 = quote(raw_digest(selected.claim))
    controls = "\n".join(map(_control_admission, CONTROLS))
    return f"""import {MODULE}

namespace WaterCarbonFeedbackInput
open GeoLean.Coupling
open GeoLean.Coupling.WaterCarbonFeedbackReplay
open GeoLean.Coupling.WaterCarbonFeedbackOriginals (Original)
open GeoLean.Coupling.WaterCarbonFeedbackStock (State)
open GeoLean.Coupling.WaterCarbonFeedbackClaim
set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

{sources}
def approvalSha256 : String := {approval_sha256}
def claimSha256 : String := {claim_sha256}
def sources : Originals :=
  ⟨protocol, configuration, model, ⟨baseline_request, baseline_trajectory⟩,
    ⟨⟨water_request, water_trajectory⟩, water_selection, water_measurement⟩,
    ⟨⟨carbon_request, carbon_trajectory⟩, carbon_selection, carbon_measurement⟩,
    ⟨stock_registration, stock_candidate, stock_output⟩⟩
def approval : Approval :=
  ⟨{quote(approved["transfer_request_sha256"])}, {quote(pins["stock_registration"])}, {quote(pins["protocol"])},
    {quote(pins["configuration"])}, {quote(pins["model"])}, {run_pin("baseline")},
    ⟨{run_pin("water")}, {field_pin("water")}⟩, ⟨{run_pin("carbon")}, {field_pin("carbon")}⟩,
    ⟨{quote(pins["stock_candidate"])}, {quote(pins["stock_output"])}⟩⟩
def claimBytes := (include_str "claim.json").toUTF8.data.toList
def wireLimits : GeoLean.Wire.Limits :=
  ⟨{min(MAX_ORIGINAL_BYTES, limits.bytes)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
def outcome := verifyBytes wireLimits {limits.arithmetic_bits} approval sources claimBytes
theorem checkedRolePins : sources.pins = approval.pins := by decide +kernel
#print axioms checkedRolePins

def waterFieldResult := (controlContext approval sources .water).checkField wireLimits
def carbonFieldResult := (controlContext approval sources .carbon).checkField wireLimits
def claimResult := GeoLean.Wire.Fields.decodeBytes (decodeClaim {limits.arithmetic_bits}) claimBytes wireLimits

macro "closeAdmission" : tactic => `(tactic|
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩)

def waterAdmission : {{ admitted : Bool // waterFieldResult.toOption.isSome = admitted }} := by closeAdmission
def carbonAdmission : {{ admitted : Bool // carbonFieldResult.toOption.isSome = admitted }} := by closeAdmission
def claimAdmission : {{ admitted : Bool // claimResult.isSome = admitted }} := by closeAdmission

theorem checkedInputAdmissions :
    Selected approval sources ∧
    waterFieldResult.toOption.isSome = waterAdmission.val ∧
    carbonFieldResult.toOption.isSome = carbonAdmission.val ∧
    claimResult.isSome = claimAdmission.val :=
  ⟨by decide +kernel, waterAdmission.property, carbonAdmission.property, claimAdmission.property⟩
#print axioms checkedInputAdmissions

abbrev CheckedTrial (axis : State) :=
  {{ trial // checkControl wireLimits approval sources axis = .ok trial }}

{controls}
theorem checkedControlAdmissions :
    waterTrials.isSome = waterControlAdmission.val ∧ carbonTrials.isSome = carbonControlAdmission.val :=
  ⟨waterControlAdmission.property, carbonControlAdmission.property⟩
#print axioms checkedControlAdmissions

abbrev RegisteredTrials :=
  Σ water : CheckedTrial .water, Σ carbon : CheckedTrial .carbon,
    {{ admitted // WaterCarbonFeedbackRuns.check water.val carbon.val sources.model = .ok admitted }}

def registeredTrials : Option RegisteredTrials := do
  let water ← waterTrials
  let carbon ← carbonTrials
  let registered ← WaterCarbonFeedbackRuns.Registered.fromStages water.val carbon.val sources.model
  return ⟨water, carbon, registered⟩

def registeredAdmission : {{ admitted : Bool // registeredTrials.isSome = admitted }} := by closeAdmission
theorem checkedRegisteredAdmission : registeredTrials.isSome = registeredAdmission.val := registeredAdmission.property
#print axioms checkedRegisteredAdmission

def ledgerTrials :
    Option (Σ trials : RegisteredTrials,
      {{ ledger // WaterCarbonFeedbackLedger.check trials.2.2.val sources.stock approval.stock = .ok ledger }}) := do
  let trials ← registeredTrials
  match exact : WaterCarbonFeedbackLedger.check trials.2.2.val sources.stock approval.stock with
  | .ok ledger => some ⟨trials, ⟨ledger, exact⟩⟩
  | .error _ => none

def stagedReplay : Option (Replayed wireLimits approval sources) := do
  let ⟨⟨water, carbon, registered⟩, ledger⟩ ← ledgerTrials
  let ⟨report, reportExact⟩ ← (WaterCarbonFeedbackBalance.review ledger.val).attach
  return ⟨checkedInputAdmissions.1, water.val, carbon.val, water.property, carbon.property,
    registered.val, registered.property, ledger.val, ledger.property, report, reportExact⟩

def ledgerAdmission : {{ admitted : Bool // ledgerTrials.isSome = admitted }} := by closeAdmission
def reportAdmission : {{ admitted : Bool // stagedReplay.isSome = admitted }} := by closeAdmission
theorem checkedLedgerAndReport :
    ledgerTrials.isSome = ledgerAdmission.val ∧ stagedReplay.isSome = reportAdmission.val :=
  ⟨ledgerAdmission.property, reportAdmission.property⟩
#print axioms checkedLedgerAndReport

def reportMatch {{α : Type}} [DecidableEq α] (project : WaterCarbonFeedbackBalance.Review → α) : Bool :=
  reportProjectionMatches stagedReplay claimResult project

def terminalMatch := reportMatch WaterCarbonFeedbackBalance.Review.horizon
def datedMatch := reportMatch WaterCarbonFeedbackBalance.Review.dated
def waterMatch := reportMatch WaterCarbonFeedbackBalance.Review.waterControl
def carbonMatch := reportMatch WaterCarbonFeedbackBalance.Review.carbonControl

def terminalAdmission : {{ equal : Bool // terminalMatch = equal }} := by closeAdmission
def datedAdmission : {{ equal : Bool // datedMatch = equal }} := by closeAdmission
def waterReportAdmission : {{ equal : Bool // waterMatch = equal }} := by closeAdmission
def carbonReportAdmission : {{ equal : Bool // carbonMatch = equal }} := by closeAdmission

theorem checkedReportProjections :
    terminalMatch = terminalAdmission.val ∧ datedMatch = datedAdmission.val ∧
    waterMatch = waterReportAdmission.val ∧ carbonMatch = carbonReportAdmission.val :=
  ⟨terminalAdmission.property, datedAdmission.property, waterReportAdmission.property, carbonReportAdmission.property⟩
#print axioms checkedReportProjections

def summaryMatch := claimProjectionMatches stagedReplay claimResult WaterCarbonFeedbackBalance.Review.decision
  Claim.decision
def summaryAdmission : {{ equal : Bool // summaryMatch = equal }} := by closeAdmission
theorem checkedSummaryAdmission : summaryMatch = summaryAdmission.val := summaryAdmission.property
#print axioms checkedSummaryAdmission

def acceptedClaims := @Accepted.fromProjections wireLimits {limits.arithmetic_bits} approval sources claimBytes
  stagedReplay claimResult rfl terminalAdmission datedAdmission waterReportAdmission carbonReportAdmission summaryAdmission

def acceptedAdmission : {{ admitted : Bool // acceptedClaims.isSome = admitted }} := by closeAdmission
theorem checkedClaimAdmission : acceptedClaims.isSome = acceptedAdmission.val := acceptedAdmission.property
#print axioms checkedClaimAdmission

def checkedClaim : Option {{ accepted : Accepted wireLimits {limits.arithmetic_bits} approval sources claimBytes //
    outcome = some accepted }} :=
  if admitted : acceptedAdmission.val = true then
    some (acceptedClaims.get (acceptedAdmission.property.trans admitted))
  else none
#print axioms checkedClaim

#eval match checkedClaim, outcome with
| some proof, some compiled =>
  if proof.val.claim.decision = compiled.claim.decision then
    "GEOLEAN_WATER_CARBON_STATUS=" ++ decisionName proof.val.claim.decision
  else "GEOLEAN_WATER_CARBON_REFUSED"
| _, _ => "GEOLEAN_WATER_CARBON_REFUSED"
end WaterCarbonFeedbackInput
"""


def replay(selected, installation, stage, *, budget):
    """Stage the measured bytes and run the fixed proof recipe."""
    generated = _render(selected, budget)
    (stage / "approval.json").write_bytes(selected.approval)
    (stage / "claim.json").write_bytes(selected.claim)
    originals = stage / "originals"
    originals.mkdir(mode=0o700)
    for role, raw in zip(ROLES, selected.originals, strict=True):
        (originals / f"{role}.json").write_bytes(raw)
    receipt = check_owned_source(
        installation, (MODULE,), METHODS, DECLARATIONS, generated, stage / "Proof.lean", budget,
        helpers=(Path(__file__),),
    )
    # Lean prints the evaluated String as a string literal.
    output = "\n".join(line[1:-1] if line.startswith('"') and line.endswith('"') else line
                       for line in receipt["input_diagnostics"].splitlines())
    require("GEOLEAN_WATER_CARBON_REFUSED" not in output.splitlines(), "WATER_CARBON_CLAIM_REFUSED")
    statuses = _STATUS_LINE.findall(output)
    require(len(statuses) == 1, "WATER_CARBON_REPLAY_REPORT")
    return {
        **receipt, "compiled_original_replay": True,
        "kernel_checked_original_admissions": [
            "role_roster", "water_field", "carbon_field", "claim_decoding", "water_control", "carbon_control",
            "registered_vector_field", "registered_paths", "stock_ledger", "balance_report",
        ],
        "kernel_checked_report_projections": ["terminal_balance", "dated_balances", "water_control", "carbon_control"],
        "kernel_checked_summary_decision": True,
        "approval_sha256": raw_digest(selected.approval), "claim_sha256": raw_digest(selected.claim),
        "originals": dict(zip(ROLES, map(raw_digest, selected.originals), strict=True)),
        "conditional_status": statuses[0],
    }
