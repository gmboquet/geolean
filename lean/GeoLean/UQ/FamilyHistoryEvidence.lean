import GeoLean.UQ.FamilyHistorySource

/-! Bind each of six approved error records to the same original execution
for its physical history and prior. Actual increment soundness is witnessed
separately by the physical path interpretation. -/
namespace GeoLean.UQ.FamilyHistoryEvidence

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open GeoLean.UQ.FamilyHistoryEnvelope (Key Member Application)
open GeoLean.UQ.FamilyHistorySource (Opened Warrants)
open scoped BigOperators

def channelName (stage : Fin 6) : String :=
  !["forcing", "boundary", "discrepancy", "coupling", "solver", "approximation"] stage

def selectedWarrant (warrants : Warrants) (stage : Fin 6) : SourceIndex :=
  ![warrants.forcing, warrants.boundary, warrants.discrepancy, warrants.coupling,
    warrants.solver, warrants.approximation] stage

structure Warrant where
  key : Key
  target : SourceIndex
  candidate : SourceIndex
  dualRequest : SourceIndex
  execution : SourceIndex
  channel : String
  opening : ℕ
  closing : ℕ
  radius : ℚ

def decodeWarrant (bits : ℕ) (value : Value) : Option Warrant := do
  let fields ← Fields.object? ["format", "history", "prior", "target", "candidate", "dual_request", "execution",
    "channel", "from_stage", "to_stage", "radius"] value
  Fields.literal? "geolean-competing-history-error-warrant/1" (← Fields.field? fields "format")
  let .string history ← Fields.field? fields "history" | none
  let .string prior ← Fields.field? fields "prior" | none
  let .string name ← Fields.field? fields "channel" | none
  let ref := fun key => Fields.field? fields key >>= decodeSourceReference
  return ⟨⟨history, prior⟩, ← ref "target", ← ref "candidate", ← ref "dual_request", ← ref "execution", name,
    ← Fields.natural? 5 (← Fields.field? fields "from_stage"),
    ← Fields.natural? 6 (← Fields.field? fields "to_stage"), ← Fields.rational? bits (← Fields.field? fields "radius")⟩

structure Original where
  bytes : List UInt8
  measured : SourceIndex

structure Evidence where
  execution : SourceIndex
  originals : Fin 6 → Original

variable {target : SourceIndex} {limits : Limits} {bits : ℕ}

def Original.Approved (input : Original) (selection : SourceIndex) : Prop :=
  input.measured = selection ∧ input.measured.bytes = input.bytes.length

instance (input : Original) (selection : SourceIndex) : Decidable (input.Approved selection) := by
  unfold Original.Approved
  infer_instance

def Warrant.Scoped (warrant : Warrant) (opened : Opened target limits bits) (execution : SourceIndex) (stage : Fin 6) :
    Prop :=
  warrant.key = opened.selected.key ∧ warrant.target = target ∧
    warrant.candidate = opened.selected.dual.candidate ∧ warrant.dualRequest = opened.selected.dual.request ∧
    warrant.execution = execution ∧ warrant.channel = channelName stage ∧ warrant.opening = stage.val ∧
    warrant.closing = stage.val + 1

instance (warrant : Warrant) (opened : Opened target limits bits) (execution : SourceIndex) (stage : Fin 6) :
    Decidable (warrant.Scoped opened execution stage) := by
  unfold Warrant.Scoped
  infer_instance

structure CheckedWarrant (opened : Opened target limits bits) (evidence : Evidence) where
  stage : Fin 6
  warrant : Warrant
  approved : (evidence.originals stage).Approved (selectedWarrant opened.selected.warrants stage)
  decoded : Fields.decodeBytes (decodeWarrant bits) (evidence.originals stage).bytes limits = some warrant
  scoped_original : warrant.Scoped opened evidence.execution stage
  exact_radius : warrant.radius = opened.output.budget.radii stage

inductive Failure where
  | rosterMismatch
  | identityMismatch (stage : Fin 6)
  | documentRejected (stage : Fin 6)
  | scopeMismatch (stage : Fin 6)
  | radiusMismatch (stage : Fin 6)
  deriving DecidableEq, Repr

def checkWarrant (opened : Opened target limits bits) (evidence : Evidence) (stage : Fin 6) :
    Except Failure (CheckedWarrant opened evidence) :=
  if approved : (evidence.originals stage).Approved (selectedWarrant opened.selected.warrants stage) then
    match original : Fields.decodeBytes (decodeWarrant bits) (evidence.originals stage).bytes limits with
    | none => .error (.documentRejected stage)
    | some warrant =>
      if scopedOriginal : warrant.Scoped opened evidence.execution stage then
        if exactRadius : warrant.radius = opened.output.budget.radii stage then
          .ok ⟨stage, warrant, approved, original, scopedOriginal, exactRadius⟩
        else .error (.radiusMismatch stage)
      else .error (.scopeMismatch stage)
  else .error (.identityMismatch stage)

theorem CheckedWarrant.original_document {opened : Opened target limits bits} {evidence : Evidence}
    (checked : CheckedWarrant opened evidence) :
    FamilyHistorySource.OriginalDocument (decodeWarrant bits) (evidence.originals checked.stage).bytes limits
      checked.warrant :=
  Fields.decodeBytes_sound checked.decoded

structure CheckedMember (target : SourceIndex) (limits : Limits) (bits : ℕ) where
  opened : Opened target limits bits
  evidence : Evidence
  warrants : List (CheckedWarrant opened evidence)
  complete : (List.finRange 6).mapM (checkWarrant opened evidence) = .ok warrants

private def openMember (opened : Opened target limits bits) (evidence : Evidence) :
    Except Failure (CheckedMember target limits bits) :=
  match verified : (List.finRange 6).mapM (checkWarrant opened evidence) with
  | .error failure => .error failure
  | .ok warrants => .ok ⟨opened, evidence, warrants, verified⟩

private def openMembers : List (Opened target limits bits) → List Evidence →
    Except Failure (List (CheckedMember target limits bits))
  | [], [] => .ok []
  | x :: xs, selected :: rest => do
    let first ← openMember x selected
    let tail ← openMembers xs rest
    return first :: tail
  | _, _ => .error .rosterMismatch

variable {originals : FamilyHistorySource.Originals} {pins : FamilyHistorySource.Pins}
  {sources : List FamilyHistorySource.MemberOriginals}

structure Certificate (base : FamilyHistorySource.Certificate originals pins limits bits sources)
    (evidence : List Evidence) where
  members : List (CheckedMember base.request.val.target limits bits)
  complete : openMembers base.opened evidence = .ok members

def replay (base : FamilyHistorySource.Certificate originals pins limits bits sources) (evidence : List Evidence) :
    Except Failure (Certificate base evidence) :=
  match checked : openMembers base.opened evidence with
  | .error failure => .error failure
  | .ok members => .ok ⟨members, checked⟩

structure ObservedApplication (member : Member) extends Application member where
  execution : SourceIndex

structure Observations (base : FamilyHistorySource.Certificate originals pins limits bits sources)
    (evidence : List Evidence) where
  selected : (i : Fin (base.opened.map Opened.member).length) →
    ObservedApplication ((base.opened.map Opened.member).get i)
  exact_executions : List.ofFn (fun i => (selected i).execution) = evidence.map Evidence.execution

theorem Certificate.requested_upper
    {base : FamilyHistorySource.Certificate originals pins limits bits sources} {evidence : List Evidence}
    (_checked : Certificate base evidence) (observations : Observations base evidence)
    (weight : Fin (base.opened.map Opened.member).length → ℝ)
    (nonnegative : ∀ i, 0 ≤ weight i) (normalized : (∑ i, weight i) = 1) :
    (∑ i, weight i * (observations.selected i).toApplication.expectation) ≤ (base.request.val.maximumUpper : ℝ) :=
  base.requested_upper (fun i => (observations.selected i).toApplication) weight nonnegative normalized

#print axioms CheckedWarrant.original_document
#print axioms Certificate.requested_upper

end GeoLean.UQ.FamilyHistoryEvidence
