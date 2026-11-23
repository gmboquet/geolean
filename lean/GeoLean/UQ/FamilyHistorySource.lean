import GeoLean.UQ.FamilyHistoryEnvelope
import GeoLean.UQ.PartitionedDualSource

/-! Replay the exact family, common output, member dual originals and approved
physical error warrants under independently selected file identities. -/
namespace GeoLean.UQ.FamilyHistorySource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open FamilyHistoryTransport (Budget)
open FamilyHistoryEnvelope (Key Member Application)
open scoped BigOperators

structure Target where
  quantity : String
  unit : String
  support : String
  window : String
  deriving DecidableEq

structure DualPins where
  candidate : SourceIndex
  request : SourceIndex
  model : SourceIndex
  law : SourceIndex
  witness : SourceIndex
  report : SourceIndex
  deriving DecidableEq

def DualPins.Binds (selected : DualPins) (actual : PartitionedDualSource.Pins) : Prop :=
  selected = ⟨actual.candidate, actual.request, actual.model, actual.law, actual.witness, actual.report⟩

instance (selected : DualPins) (actual : PartitionedDualSource.Pins) : Decidable (selected.Binds actual) := by
  unfold DualPins.Binds
  infer_instance

structure Warrants where
  forcing : SourceIndex
  boundary : SourceIndex
  discrepancy : SourceIndex
  coupling : SourceIndex
  solver : SourceIndex
  approximation : SourceIndex
  deriving DecidableEq

structure Selection where
  key : Key
  target : SourceIndex
  dual : DualPins
  warrants : Warrants
  deriving DecidableEq

structure Request where
  target : SourceIndex
  members : List Selection
  maximumUpper : ℚ
  deriving DecidableEq

structure Output where
  key : Key
  budget : Budget
  dualUpper : ℚ
  physicalUpper : ℚ

structure Report where
  selected : Request
  outputs : List Output
  familyUpper : ℚ

private abbrev Obj := List (String × Value)

private def ref? (fields : Obj) (key : String) : Option SourceIndex :=
  Fields.field? fields key >>= decodeSourceReference

private def named? (fields : Obj) (key : String) : Option String := do
  let .string name ← Fields.field? fields key | none
  guard (!name.isEmpty)
  return name

private def rat? (bits : ℕ) (fields : Obj) (key : String) : Option ℚ :=
  Fields.field? fields key >>= Fields.rational? bits

def decodeTarget (value : Value) : Option Target := do
  let fields ← Fields.object? ["format", "quantity", "unit", "support", "window"] value
  Fields.literal? "geolean-history-common-output/1" (← Fields.field? fields "format")
  return ⟨← named? fields "quantity", ← named? fields "unit", ← named? fields "support", ← named? fields "window"⟩

private def key? (fields : Obj) : Option Key := do
  return ⟨← named? fields "history", ← named? fields "prior"⟩

private def dualPins? (value : Value) : Option DualPins := do
  let fields ← Fields.object? ["candidate", "request", "model", "law", "witness", "report"] value
  return ⟨← ref? fields "candidate", ← ref? fields "request", ← ref? fields "model",
    ← ref? fields "law", ← ref? fields "witness", ← ref? fields "report"⟩

private abbrev channels := ["forcing", "boundary", "discrepancy", "coupling", "solver", "approximation"]

private def warrants? (value : Value) : Option Warrants := do
  let fields ← Fields.object? channels value
  return ⟨← ref? fields "forcing", ← ref? fields "boundary", ← ref? fields "discrepancy",
    ← ref? fields "coupling", ← ref? fields "solver", ← ref? fields "approximation"⟩

private def selection? (value : Value) : Option Selection := do
  let fields ← Fields.object? ["history", "prior", "target", "dual", "warrants"] value
  return ⟨← key? fields, ← ref? fields "target",
    ← dualPins? (← Fields.field? fields "dual"), ← warrants? (← Fields.field? fields "warrants")⟩

def decodeRequest (bits : ℕ) (value : Value) : Option Request := do
  let fields ← Fields.object? ["format", "target", "members", "maximum_upper"] value
  Fields.literal? "geolean-competing-history-robust-transport/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "target", ← Fields.array? selection? (← Fields.field? fields "members"),
    ← rat? bits fields "maximum_upper"⟩

private def budget? (bits : ℕ) (value : Value) : Option Budget := do
  let fields ← Fields.object? channels value
  return ⟨← rat? bits fields "forcing", ← rat? bits fields "boundary", ← rat? bits fields "discrepancy",
    ← rat? bits fields "coupling", ← rat? bits fields "solver", ← rat? bits fields "approximation"⟩

private def output? (bits : ℕ) (value : Value) : Option Output := do
  let fields ← Fields.object? ["history", "prior", "budget", "dual_upper", "physical_upper"] value
  return ⟨← key? fields, ← budget? bits (← Fields.field? fields "budget"),
    ← rat? bits fields "dual_upper", ← rat? bits fields "physical_upper"⟩

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "selected", "outputs", "family_upper"] value
  Fields.literal? "geolean-competing-history-robust-result/1" (← Fields.field? fields "format")
  return ⟨← decodeRequest bits (← Fields.field? fields "selected"),
    ← Fields.array? (output? bits) (← Fields.field? fields "outputs"), ← rat? bits fields "family_upper"⟩

structure Originals where
  request : List UInt8
  target : List UInt8
  report : List UInt8

structure Pins where
  request : SourceIndex
  report : SourceIndex
  approved : Request

def Pins.Binds (pins : Pins) (originals : Originals) (request : Request) : Prop :=
  request = pins.approved ∧ pins.request.bytes = originals.request.length ∧
    request.target.bytes = originals.target.length ∧ pins.report.bytes = originals.report.length ∧
    [pins.request.digest, request.target.digest, pins.report.digest].Nodup

instance (pins : Pins) (originals : Originals) (request : Request) : Decidable (pins.Binds originals request) := by
  unfold Pins.Binds
  infer_instance

structure MemberOriginals where
  bytes : PartitionedDualSource.Originals
  pins : PartitionedDualSource.Pins

structure Opened (target : SourceIndex) (limits : Limits) (bits : ℕ) where
  selected : Selection
  output : Output
  source : MemberOriginals
  same_target : selected.target = target
  same_key : selected.key = output.key
  same_dual : selected.dual.Binds source.pins
  original_dual : PartitionedDualSource.Certificate source.bytes source.pins limits bits
  error_budget : output.budget.Valid original_dual.docs.profile
  exact_dual : output.dualUpper = original_dual.docs.profile.dualUpper
  exact_upper : output.physicalUpper = output.budget.upper original_dual.docs.profile

def Opened.member {target : SourceIndex} {limits : Limits} {bits : ℕ} (opened : Opened target limits bits) : Member :=
  ⟨opened.selected.key, opened.original_dual.docs.profile, opened.output.budget⟩

inductive Failure where
  | requestRejected
  | targetRejected
  | reportRejected
  | originalMismatch
  | selectionMismatch
  | rosterMismatch
  | memberIdentityMismatch
  | memberDualRejected (failure : PartitionedDualSource.Failure)
  | memberBudgetRejected
  | memberProjectionMismatch
  | familyProjectionMismatch
  | ceilingExceeded
  deriving DecidableEq, Repr

private def openMember (target : SourceIndex) (limits : Limits) (bits : ℕ)
    (selected : Selection) (output : Output) (source : MemberOriginals) :
    Except Failure (Opened target limits bits) :=
  if identity : selected.target = target ∧ selected.key = output.key ∧ selected.dual.Binds source.pins then
    match PartitionedDualSource.replay source.bytes source.pins limits bits with
    | .error failure => .error (.memberDualRejected failure)
    | .ok dual =>
      if budget : output.budget.Valid dual.docs.profile then
        if exact : output.dualUpper = dual.docs.profile.dualUpper ∧
            output.physicalUpper = output.budget.upper dual.docs.profile then
          .ok ⟨selected, output, source, identity.1, identity.2.1, identity.2.2, dual, budget, exact.1, exact.2⟩
        else .error .memberProjectionMismatch
      else .error .memberBudgetRejected
  else .error .memberIdentityMismatch

private def openRoster (target : SourceIndex) (limits : Limits) (bits : ℕ) :
    List Selection → List Output → List MemberOriginals → Except Failure (List (Opened target limits bits))
  | [], [], [] => .ok []
  | proposed :: remaining, output :: outputs, source :: sources => do
    let admitted ← openMember target limits bits proposed output source
    let rest ← openRoster target limits bits remaining outputs sources
    return admitted :: rest
  | _, _, _ => .error .rosterMismatch

private abbrev Decoded {α : Type} (decode : Value → Option α) (bytes : List UInt8) (limits : Limits) :=
  {document : α // Fields.decodeBytes decode bytes limits = some document}

private def requireDecode {α : Type} (failure : Failure) (decode : Value → Option α)
    (bytes : List UInt8) (limits : Limits) : Except Failure (Decoded decode bytes limits) :=
  match found : Fields.decodeBytes decode bytes limits with
  | none => .error failure
  | some document => .ok ⟨document, found⟩

structure Certificate (originals : Originals) (pins : Pins) (limits : Limits) (bits : ℕ)
    (sources : List MemberOriginals) where
  request : Decoded (decodeRequest bits) originals.request limits
  target : Decoded decodeTarget originals.target limits
  report : Decoded (decodeReport bits) originals.report limits
  approved : pins.Binds originals request.val
  exact_request : report.val.selected = request.val
  opened : List (Opened request.val.target limits bits)
  exact_inputs : openRoster request.val.target limits bits request.val.members report.val.outputs sources = .ok opened
  family : FamilyHistoryEnvelope.Certificate (opened.map Opened.member) (request.val.members.map Selection.key)
    report.val.familyUpper
  ceiling : report.val.familyUpper ≤ request.val.maximumUpper

def replay (originals : Originals) (pins : Pins) (limits : Limits) (bits : ℕ) (sources : List MemberOriginals) :
    Except Failure (Certificate originals pins limits bits sources) := do
  let request ← requireDecode .requestRejected (decodeRequest bits) originals.request limits
  if approved : pins.Binds originals request.val then
    let target ← requireDecode .targetRejected decodeTarget originals.target limits
    let report ← requireDecode .reportRejected (decodeReport bits) originals.report limits
    if same : report.val.selected = request.val then
      match exactInputs : openRoster request.val.target limits bits request.val.members report.val.outputs sources with
      | .error failure => .error failure
      | .ok opened =>
        if family : FamilyHistoryEnvelope.Valid (opened.map Opened.member) (request.val.members.map Selection.key)
            report.val.familyUpper then
          if ceiling : report.val.familyUpper ≤ request.val.maximumUpper then
            .ok ⟨request, target, report, approved, same, opened, exactInputs,
              FamilyHistoryEnvelope.checked_certificate family, ceiling⟩
          else .error .ceilingExceeded
        else .error .familyProjectionMismatch
    else .error .selectionMismatch
  else .error .originalMismatch

def OriginalDocument {α : Type} (decode : Value → Option α) (bytes : List UInt8) (limits : Limits)
    (document : α) : Prop :=
  ∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧ decode value = some document

variable {originals : Originals} {pins : Pins} {limits : Limits} {bits : ℕ}
    {sources : List MemberOriginals}

theorem Certificate.original_documents (checked : Certificate originals pins limits bits sources) :
    OriginalDocument (decodeRequest bits) originals.request limits checked.request.val ∧
      OriginalDocument decodeTarget originals.target limits checked.target.val ∧
      OriginalDocument (decodeReport bits) originals.report limits checked.report.val :=
  ⟨Fields.decodeBytes_sound checked.request.property, Fields.decodeBytes_sound checked.target.property,
    Fields.decodeBytes_sound checked.report.property⟩

theorem Certificate.requested_upper (checked : Certificate originals pins limits bits sources)
    (selected : (i : Fin (checked.opened.map Opened.member).length) → Application ((checked.opened.map Opened.member).get i))
    (weight : Fin (checked.opened.map Opened.member).length → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (normalized : (∑ i, weight i) = 1) :
    (∑ i, weight i * (selected i).expectation) ≤ (checked.request.val.maximumUpper : ℝ) :=
  (checked.family.adopted_mixture_bound selected weight nonnegative normalized).trans (by exact_mod_cast checked.ceiling)

#print axioms Certificate.original_documents
#print axioms Certificate.requested_upper

end GeoLean.UQ.FamilyHistorySource
