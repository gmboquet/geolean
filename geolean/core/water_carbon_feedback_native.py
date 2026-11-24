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
_REPLAY_DECLARATIONS = (
    "WaterCarbonFeedbackInput.checkedRolePins",
    "WaterCarbonFeedbackInput.checkedInputAdmissions",
    "WaterCarbonFeedbackInput.checkedControlAdmissions",
    "WaterCarbonFeedbackInput.checkedRegisteredAdmission",
    "WaterCarbonFeedbackInput.checkedLedgerAndReport",
)
DECLARATIONS = (
    *_REPLAY_DECLARATIONS,
    "WaterCarbonFeedbackInput.checkedReportProjections",
    "WaterCarbonFeedbackInput.checkedSummaryAdmission",
    "WaterCarbonFeedbackInput.checkedClaimAdmission",
    "WaterCarbonFeedbackInput.checkedClaim",
)
PROJECTED_DECLARATION = "WaterCarbonFeedbackInput.checkedProjectedClaim"
CONTROLLED_FEEDBACK_DECLARATION = "WaterCarbonFeedbackInput.checkedControlledFeedback"
CONTROLLED_FEEDBACK_FORMAT = "geolean-water-carbon-controlled-feedback-statement/1"
CONTROLLED_FEEDBACK_ROLE = "controlled_feedback"
CONTROLLED_FEEDBACK_FILENAME = "claim-" + CONTROLLED_FEEDBACK_ROLE
MAX_ORIGINAL_BYTES = 1_048_576
MAX_FEEDBACK_STATEMENT_BYTES = 2 * MAX_ORIGINAL_BYTES
_PIN = re.compile(r"sha256:[0-9a-f]{64}")
_STATUS_LINE = re.compile(r"(?m)^GEOLEAN_WATER_CARBON_STATUS=(WITHIN_TOLERANCE|REJECTED|OPEN)$")
_PROJECTED_CLAIM_PREFIX = "GEOLEAN_WATER_CARBON_PROJECTED_CLAIM="
_CONTROLLED_FEEDBACK_PREFIX = "GEOLEAN_WATER_CARBON_CONTROLLED_FEEDBACK_STATEMENT="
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


@dataclass(frozen=True)
class ControlledFeedbackBinding:
    publication: str
    proof_request: str
    link_graph: str
    published_approval: str
    candidate: tuple[str, str, str]
    original: bytes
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


def _render(selected, budget, *, project=False, statement=None):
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
    controls = "\n".join(map(_control_admission, CONTROLS))
    bits = limits.arithmetic_bits
    claim_pin = claim_bytes = claim_outcome = claim_result = claim_admission = claim_check = claim_proof = ""
    if not project:
        claim_pin = f"def claimSha256 : String := {quote(raw_digest(selected.claim))}\n"
        claim_bytes = 'def claimBytes := (include_str "claim.json").toUTF8.data.toList\n'
        claim_outcome = f"def outcome := verifyBytes wireLimits {bits} approval sources claimBytes\n"
        claim_result = f"def claimResult := GeoLean.Wire.Fields.decodeBytes (decodeClaim {bits}) claimBytes wireLimits\n"
        claim_admission = "def claimAdmission : { admitted : Bool // claimResult.isSome = admitted } := by closeAdmission\n"
        claim_check = " ∧\n    claimResult.isSome = claimAdmission.val"
        claim_proof = ", claimAdmission.property"
    source = f"""import {MODULE}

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
{claim_pin}def sources : Originals :=
  ⟨protocol, configuration, model, ⟨baseline_request, baseline_trajectory⟩,
    ⟨⟨water_request, water_trajectory⟩, water_selection, water_measurement⟩,
    ⟨⟨carbon_request, carbon_trajectory⟩, carbon_selection, carbon_measurement⟩,
    ⟨stock_registration, stock_candidate, stock_output⟩⟩
def approval : Approval :=
  ⟨{quote(approved["transfer_request_sha256"])}, {quote(pins["stock_registration"])}, {quote(pins["protocol"])},
    {quote(pins["configuration"])}, {quote(pins["model"])}, {run_pin("baseline")},
    ⟨{run_pin("water")}, {field_pin("water")}⟩, ⟨{run_pin("carbon")}, {field_pin("carbon")}⟩,
    ⟨{quote(pins["stock_candidate"])}, {quote(pins["stock_output"])}⟩⟩
{claim_bytes}def wireLimits : GeoLean.Wire.Limits :=
  ⟨{min(MAX_ORIGINAL_BYTES, limits.bytes)}, {limits.depth}, {limits.nodes}, {limits.string_chars}⟩
{claim_outcome}theorem checkedRolePins : sources.pins = approval.pins := by decide +kernel
#print axioms checkedRolePins

def waterFieldResult := (controlContext approval sources .water).checkField wireLimits
def carbonFieldResult := (controlContext approval sources .carbon).checkField wireLimits
{claim_result}
macro "closeAdmission" : tactic => `(tactic|
  first | exact ⟨true, by decide +kernel⟩ | exact ⟨false, by decide +kernel⟩)

def waterAdmission : {{ admitted : Bool // waterFieldResult.toOption.isSome = admitted }} := by closeAdmission
def carbonAdmission : {{ admitted : Bool // carbonFieldResult.toOption.isSome = admitted }} := by closeAdmission
{claim_admission}
theorem checkedInputAdmissions :
    Selected approval sources ∧
    waterFieldResult.toOption.isSome = waterAdmission.val ∧
    carbonFieldResult.toOption.isSome = carbonAdmission.val{claim_check} :=
  ⟨by decide +kernel, waterAdmission.property, carbonAdmission.property{claim_proof}⟩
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

"""
    if project:
        return source + _projected_tail(limits, statement)
    return source + f"""def reportMatch {{α : Type}} [DecidableEq α] (project : WaterCarbonFeedbackBalance.Review → α) : Bool :=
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

def acceptedClaims := @Accepted.fromProjections wireLimits {bits} approval sources claimBytes
  stagedReplay claimResult rfl terminalAdmission datedAdmission waterReportAdmission carbonReportAdmission summaryAdmission

def acceptedAdmission : {{ admitted : Bool // acceptedClaims.isSome = admitted }} := by closeAdmission
theorem checkedClaimAdmission : acceptedClaims.isSome = acceptedAdmission.val := acceptedAdmission.property
#print axioms checkedClaimAdmission

def checkedClaim : Option {{ accepted : Accepted wireLimits {bits} approval sources claimBytes //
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


def _projected_tail(limits, statement):
    bits = limits.arithmetic_bits
    source = f"""abbrev ReplayProjection := Σ fresh : Replayed wireLimits approval sources,
  ProjectedClaim wireLimits {bits} fresh.report

def projections : Option ReplayProjection := do
  let fresh ← stagedReplay
  let claim ← projectReplay {bits} fresh
  return ⟨fresh, claim⟩

theorem projectionPresent : projections.isSome = true := by decide +kernel

def projection := projections.get projectionPresent
def emittedClaim := projection.2.bytes

def checkedProjectedClaim : {{ accepted : Accepted wireLimits {bits} approval sources emittedClaim //
    verifyBytes wireLimits {bits} approval sources emittedClaim = some accepted }} :=
  ProjectedClaim.accepted (replayed := projection.1) projection.2
#print axioms checkedProjectedClaim
"""
    if statement is not None:
        source += _controlled_feedback_proof(statement)
    emit_statement = ""
    if statement is not None:
        emit_statement = f'  IO.println ("{_CONTROLLED_FEEDBACK_PREFIX}" ++ String.fromUTF8! ⟨emittedFeedbackStatement.toArray⟩)\n'
    return source + f"""

#eval do
  IO.println ("{_PROJECTED_CLAIM_PREFIX}" ++ String.fromUTF8! ⟨emittedClaim.toArray⟩)
{emit_statement}  IO.println ("GEOLEAN_WATER_CARBON_STATUS=" ++ decisionName checkedProjectedClaim.val.claim.decision)
end WaterCarbonFeedbackInput
"""


def _controlled_feedback_proof(statement):
    publication, proof_request, link_graph, published_approval, source, build, registry = (
        json.dumps(_pin(pin)) for pin in (statement.publication, statement.proof_request, statement.link_graph,
                                         statement.published_approval, *statement.candidate)
    )
    return f"""
def feedbackContext : ControlledFeedbackContext :=
  ⟨{publication}, {proof_request}, {link_graph}, {published_approval}, approvalSha256,
    ({source}, {build}, {registry})⟩
def emittedFeedbackStatement := controlledFeedbackBytes feedbackContext approval.model emittedClaim

def checkedControlledFeedback :=
  ControlledFeedbackStatement.ofProjection feedbackContext projection.1 projection.2
#print axioms checkedControlledFeedback
"""


def _emitted_bytes(output, prefix, code):
    lines = [line.removeprefix(prefix) for line in output.splitlines() if line.startswith(prefix)]
    require(len(lines) == 1, code)
    return lines[0].encode("utf-8")


def _projected_output(output, status, selected, budget):
    raw = _emitted_bytes(output, _PROJECTED_CLAIM_PREFIX, "WATER_CARBON_PROJECTED_REPORT")
    available = budget.limits.bytes - len(selected.approval) - sum(map(len, selected.originals))
    require(0 < len(raw) <= min(available, MAX_ORIGINAL_BYTES), "WATER_CARBON_INPUT_BYTES")
    value = decode(raw, budget.limits)
    require(type(value) is dict and value.get("conditional_status") == status
            and raw == canonical(value, budget.limits), "WATER_CARBON_PROJECTED_REPORT")
    budget.tick(len(raw))
    return raw


def _replay(selected, installation, stage, budget, *, project, statement=None):
    generated = _render(selected, budget, project=project, statement=statement)
    (stage / "approval.json").write_bytes(selected.approval)
    claim_path = stage / "claim.json"
    if project:
        require(not claim_path.exists() and not claim_path.is_symlink(), "WATER_CARBON_PROJECTED_CLAIM_EXISTS")
    else:
        claim_path.write_bytes(selected.claim)
    originals = stage / "originals"
    originals.mkdir(mode=0o700)
    for role, raw in zip(ROLES, selected.originals, strict=True):
        (originals / f"{role}.json").write_bytes(raw)
    methods, declarations = METHODS, DECLARATIONS
    if project:
        methods = (*methods, MODULE + ".ProjectedClaim.accepted")
        declarations = (*_REPLAY_DECLARATIONS, PROJECTED_DECLARATION)
    if statement is not None:
        declarations = (*declarations, CONTROLLED_FEEDBACK_DECLARATION)
    receipt = check_owned_source(
        installation, (MODULE,), methods, declarations, generated, stage / "Proof.lean", budget,
        helpers=(Path(__file__),),
    )
    # Lean prints the evaluated String as a string literal.
    output = "\n".join(line[1:-1] if line.startswith('"') and line.endswith('"') else line
                       for line in receipt["input_diagnostics"].splitlines())
    require("GEOLEAN_WATER_CARBON_REFUSED" not in output.splitlines(), "WATER_CARBON_CLAIM_REFUSED")
    statuses = _STATUS_LINE.findall(output)
    require(len(statuses) == 1, "WATER_CARBON_REPLAY_REPORT")
    claim_metadata = {}
    if project:
        claim = _projected_output(output, statuses[0], selected, budget)
        if statement is not None:
            code = "WATER_CARBON_SIGNED_FEEDBACK_STATEMENT"
            emitted = _emitted_bytes(output, _CONTROLLED_FEEDBACK_PREFIX, code)
            require(emitted == statement.original and claim == statement.claim, code)
            with (stage / CONTROLLED_FEEDBACK_FILENAME).open("xb") as stream:
                stream.write(emitted)
            claim_metadata["controlled_feedback_statement"] = {
                "declaration": CONTROLLED_FEEDBACK_DECLARATION, "statement_sha256": raw_digest(emitted),
            }
        with claim_path.open("xb") as stream:
            stream.write(claim)
        claim_metadata.update(claim_origin="projected_from_kernel_replay", claim_declaration=PROJECTED_DECLARATION)
    else:
        claim = selected.claim
    return {
        **receipt, **claim_metadata, "compiled_original_replay": True,
        "kernel_checked_original_admissions": [
            "role_roster", "water_field", "carbon_field", "claim_decoding", "water_control", "carbon_control",
            "registered_vector_field", "registered_paths", "stock_ledger", "balance_report",
        ],
        "kernel_checked_report_projections": ["terminal_balance", "dated_balances", "water_control", "carbon_control"],
        "kernel_checked_summary_decision": True,
        "approval_sha256": raw_digest(selected.approval), "claim_sha256": raw_digest(claim),
        "originals": dict(zip(ROLES, map(raw_digest, selected.originals), strict=True)),
        "conditional_status": statuses[0],
    }


def replay(selected, installation, stage, *, budget):
    """Stage the measured role files and verify the independently pinned claim."""
    return _replay(selected, installation, stage, budget, project=False)


def replay_projected(selected, installation, stage, *, budget, statement=None):
    """Certify and emit the kernel's canonical claim from the measured roles."""
    return _replay(selected, installation, stage, budget, project=True, statement=statement)
