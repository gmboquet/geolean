import GeoLean.UQ.PilotBranchEvidence
import GeoLean.UQ.PilotInversePrecision
import GeoLean.Statistics.StatisticalProgramReplay

/-! Decode the exact frozen pilot uncertainty criteria, source selections
and observed decisions. The separate evidence binder supplies the original
forward and inverse calculations selected by this packet. -/
namespace GeoLean.UQ.PilotUtilitySource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open CalibratedPosteriorBounds (Direction)
open CoupledModeApproximation (Status)
open PilotUncertaintyUtility
open PilotUncertaintyRoster (Row familyDecision)

structure RowSelection where
  criterion : Criterion
  forward : PilotForwardEvidence.Identities
  roles : ForwardJointExecution.Roles
  inverse : PilotInversePrecision.Selection
  deriving DecidableEq

def RowSelection.forwardSelection (row : RowSelection) : PilotForwardEvidence.Selection :=
  ⟨row.criterion.scope, row.forward, row.roles⟩

structure Registration where
  branches : List PilotBranchEvidence.Selection
  rows : List RowSelection
  deriving DecidableEq

structure PublishedRow where
  scope : Scope
  forward : ForwardSource.Interval
  coverageLower : ℚ
  inverseStatus : Status
  decisions : Decisions
  deriving DecidableEq

def PublishedRow.observation (published : PublishedRow) : Observation :=
  ⟨published.forward, published.coverageLower, PilotInversePrecision.probabilityBand published.inverseStatus⟩

def PublishedRow.asRow (published : PublishedRow) (selected : RowSelection) : Row :=
  ⟨selected.criterion, published.scope, published.observation⟩

structure Report where
  request : SourceIndex
  rows : List PublishedRow
  summary : Assessment

private abbrev Object := List (String × Value)

private def reference? (fields : Object) (key : String) : Option SourceIndex :=
  Fields.field? fields key >>= decodeSourceReference

private def rational? (bits : ℕ) (fields : Object) (key : String) : Option ℚ :=
  Fields.field? fields key >>= Fields.rational? bits

private def label? (fields : Object) (key : String) : Option String := do
  let .string label ← Fields.field? fields key | none
  guard (!label.isEmpty)
  return label

private def direction? : Value → Option Direction
  | .string "before" => some .before
  | .string "after" => some .after
  | .string "tie" => some .tie
  | _ => none

private def branchFields? (fields : Object) : Option PilotBranchEvidence.Branch := do
  return ⟨← reference? fields "graph", ← label? fields "history", ← label? fields "prior", ← label? fields "mode"⟩

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["graph", "target", "space", "time", "history", "prior", "mode",
    "inverse_target", "inverse_order"] value
  let branch ← branchFields? fields
  return ⟨branch.graph, ← reference? fields "target", ← reference? fields "space", ← reference? fields "time",
    branch.history, branch.prior, branch.mode, ← label? fields "inverse_target",
    ← direction? (← Fields.field? fields "inverse_order")⟩

private def branchSelection? (value : Value) : Option PilotBranchEvidence.Selection := do
  let fields ← Fields.object? ["graph", "history", "prior", "mode", "joint_law", "request", "report"] value
  return ⟨← branchFields? fields, ⟨← reference? fields "joint_law", ← reference? fields "request", ← reference? fields "report"⟩⟩

private def forward? (value : Value) : Option PilotForwardEvidence.Identities := do
  let fields ← Fields.object? ["candidate", "source", "request", "input_law", "pushforward"] value
  return ⟨← reference? fields "candidate", ← reference? fields "source", ← reference? fields "request",
    ← reference? fields "input_law", ← reference? fields "pushforward"⟩

private def roles? (value : Value) : Option ForwardJointExecution.Roles := do
  let fields ← Fields.object? ["reference", "distribution", "sampling", "discretization", "solver",
    "surrogate", "numerical"] value
  return ⟨← reference? fields "reference", ← reference? fields "distribution", ← reference? fields "sampling",
    ← reference? fields "discretization", ← reference? fields "solver", ← reference? fields "surrogate",
    ← reference? fields "numerical"⟩

private def inverse? (value : Value) : Option PilotInversePrecision.Selection := do
  let fields ← Fields.object? ["candidate", "request", "report", "warrant"] value
  return ⟨← reference? fields "candidate", ← reference? fields "request", ← reference? fields "report",
    ← reference? fields "warrant"⟩

private def rowSelection? (bits : ℕ) (value : Value) : Option RowSelection := do
  let fields ← Fields.object? ["scope", "minimum_coverage", "maximum_forward_width", "maximum_inverse_width",
    "forward", "event_roles", "inverse"] value
  let criterion : Criterion :=
    ⟨← scope? (← Fields.field? fields "scope"), ← rational? bits fields "minimum_coverage",
      ← rational? bits fields "maximum_forward_width", ← rational? bits fields "maximum_inverse_width"⟩
  return ⟨criterion, ← forward? (← Fields.field? fields "forward"),
    ← roles? (← Fields.field? fields "event_roles"), ← inverse? (← Fields.field? fields "inverse")⟩

def decodeRequest (bits : ℕ) (value : Value) : Option Registration := do
  let fields ← Fields.object? ["format", "branches", "rows"] value
  Fields.literal? "geolean-pilot-coupled-uncertainty-utility/1" (← Fields.field? fields "format")
  return ⟨← Fields.array? branchSelection? (← Fields.field? fields "branches"),
    ← Fields.array? (rowSelection? bits) (← Fields.field? fields "rows")⟩

private def assessment? : Value → Option Assessment
  | .string "met" => some .met
  | .string "adverse" => some .adverse
  | .string "unresolved" => some .unresolved
  | _ => none

private def inverseStatus? (bits : ℕ) : Value → Option Status
  | .string "zero-evidence" => some .zeroEvidence
  | .string "normalizer-unresolved" => some .normalizerUnresolved
  | value => do
    let band ← ForwardSource.decodeInterval bits value
    return .conditional (band.lower, band.upper)

private def publishedRow? (bits : ℕ) (value : Value) : Option PublishedRow := do
  let fields ← Fields.object? ["scope", "forward", "coverage_lower", "inverse", "coverage_decision",
    "forward_decision", "inverse_decision"] value
  return ⟨← scope? (← Fields.field? fields "scope"), ← ForwardSource.decodeInterval bits (← Fields.field? fields "forward"),
    ← rational? bits fields "coverage_lower", ← inverseStatus? bits (← Fields.field? fields "inverse"),
    ⟨← assessment? (← Fields.field? fields "coverage_decision"), ← assessment? (← Fields.field? fields "forward_decision"),
     ← assessment? (← Fields.field? fields "inverse_decision")⟩⟩

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "request", "rows", "summary"] value
  Fields.literal? "geolean-pilot-coupled-uncertainty-result/1" (← Fields.field? fields "format")
  return ⟨← reference? fields "request", ← Fields.array? (publishedRow? bits) (← Fields.field? fields "rows"),
    ← assessment? (← Fields.field? fields "summary")⟩

def Registration.BranchesExact (registered : Registration) : Prop :=
  let branches := registered.branches.map PilotBranchEvidence.Selection.branch
  let scopes := registered.rows.map (PilotBranchEvidence.branchOf ∘ Criterion.scope ∘ RowSelection.criterion)
  branches.Nodup ∧ (∀ key ∈ branches, key ∈ scopes) ∧ (∀ key ∈ scopes, key ∈ branches)

instance (registered : Registration) : Decidable registered.BranchesExact := by
  unfold Registration.BranchesExact
  infer_instance

def checkedRows (selected : Registration) (report : Report) : List Row :=
  selected.rows.zipWith (fun required issued => issued.asRow required) report.rows

structure Pins where
  request : SourceIndex
  report : SourceIndex
  deriving DecidableEq

structure Originals where
  request : List UInt8
  report : List UInt8
  measured : Pins

private abbrev Decoded {α : Type} (decoder : Value → Option α) (bytes : List UInt8) (limits : Limits) :=
  {doc : α // Fields.decodeBytes decoder bytes limits = some doc}

structure Certificate (originals : Originals) (pins : Pins) (approved : Registration) (limits : Limits) (bits : ℕ) where
  request : Decoded (decodeRequest bits) originals.request limits
  report : Decoded (decodeReport bits) originals.report limits
  identities : originals.measured = pins ∧ pins.request.bytes = originals.request.length ∧ pins.report.bytes = originals.report.length
  exact_request : request.val = approved
  report_request : report.val.request = pins.request
  branches : approved.BranchesExact
  count_exact : report.val.rows.length = approved.rows.length
  roster : PilotUncertaintyRoster.Certificate (approved.rows.map RowSelection.criterion) (checkedRows approved report.val)
  decisions : report.val.rows.map PublishedRow.decisions = (checkedRows approved report.val).map Row.decisions
  summary : report.val.summary = familyDecision (checkedRows approved report.val)

inductive Failure
  | originalMismatch
  | requestRejected
  | reportRejected
  | selectionMismatch
  | reportRequestMismatch
  | branchRosterMismatch
  | countMismatch
  | rowRejected (failure : PilotUncertaintyRoster.Failure)
  | decisionMismatch
  | summaryMismatch
  deriving DecidableEq, Repr

private def requireDecode {α : Type} (failure : Failure) (decode : Value → Option α) (bytes : List UInt8)
    (limits : Limits) : Except Failure (Decoded decode bytes limits) :=
  match exact : Fields.decodeBytes decode bytes limits with
  | none => .error failure
  | some doc => .ok ⟨doc, exact⟩

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def replay (originals : Originals) (pins : Pins) (approved : Registration) (limits : Limits) (bits : ℕ) :
    Except Failure (Certificate originals pins approved limits bits) := do
  let identities ← require (originals.measured = pins ∧ pins.request.bytes = originals.request.length ∧
    pins.report.bytes = originals.report.length) .originalMismatch
  let request ← requireDecode .requestRejected (decodeRequest bits) originals.request limits
  let report ← requireDecode .reportRejected (decodeReport bits) originals.report limits
  let selected ← require (request.val = approved) .selectionMismatch
  let reportRequest ← require (report.val.request = pins.request) .reportRequestMismatch
  let branches ← require approved.BranchesExact .branchRosterMismatch
  let count ← require (report.val.rows.length = approved.rows.length) .countMismatch
  let rows := checkedRows approved report.val
  let roster ← (PilotUncertaintyRoster.check (approved.rows.map RowSelection.criterion) rows).mapError .rowRejected
  let decisions ← require (report.val.rows.map PublishedRow.decisions = rows.map Row.decisions) .decisionMismatch
  let summary ← require (report.val.summary = familyDecision rows) .summaryMismatch
  return ⟨request, report, identities.down, selected.down, reportRequest.down, branches.down, count.down,
    roster, decisions.down, summary.down⟩

private def OriginalDocument {α : Type} (decoder : Value → Option α) (bytes : List UInt8) (limits : Limits)
    (original : α) : Prop :=
  ∃ value, GeoLean.Wire.Grammar.ByteDocument bytes value ∧ GeoLean.Wire.Grammar.Admissible limits bytes value ∧
    decoder value = some original

theorem Certificate.original_documents (checked : Certificate originals pins approved limits bits) :
    OriginalDocument (decodeRequest bits) originals.request limits approved ∧
      OriginalDocument (decodeReport bits) originals.report limits checked.report.val :=
  ⟨checked.exact_request ▸ Fields.decodeBytes_sound checked.request.property,
    Fields.decodeBytes_sound checked.report.property⟩

#print axioms Certificate.original_documents

end GeoLean.UQ.PilotUtilitySource
