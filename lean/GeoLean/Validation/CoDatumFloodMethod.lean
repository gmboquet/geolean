import GeoLean.Validation.CoDatumFloodReading

/-! The prospective method keeps the original depth and extent
tolerances, complete ordered patch calibrations and one exact family law
for every conditional contrast-error warrant. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource (Declaration decodeDeclaration)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded)
open RegisteredAllowanceCriteria (Warrant)

structure CalibrationInput where
  original : Document
  evidence : List Document

inductive CalibrationBatch (scope : SurveyScope) (adoptedAt : ℕ) (limits : Limits) :
    List Patch → List CalibrationInput → Type
  | nil : CalibrationBatch scope adoptedAt limits [] []
  | cons {patch input patches inputs}
      (one : CheckedCalibration scope adoptedAt patch input.original input.evidence limits)
      (remaining : CalibrationBatch scope adoptedAt limits patches inputs) :
      CalibrationBatch scope adoptedAt limits (patch :: patches) (input :: inputs)

def CalibrationBatch.values {scope adoptedAt limits patches inputs} :
    CalibrationBatch scope adoptedAt limits patches inputs → List Calibration
  | .nil => []
  | .cons one tail => one.decoded.val :: tail.values

theorem CalibrationBatch.complete {scope adoptedAt limits patches inputs}
    (checked : CalibrationBatch scope adoptedAt limits patches inputs) : checked.values.length = patches.length := by
  induction checked with
  | nil => rfl
  | cons _ _ ih => simp [CalibrationBatch.values, ih]

structure DepthCriterion where
  cell : String
  tolerance : ℚ
  deriving DecidableEq

structure SurveyMethod where
  scope : SurveyScope
  issuedAt : ℕ
  depth : List DepthCriterion
  extentTolerance : ℚ
  risk : Option Declaration

private def depthCriterion? (value : Value) : Option DepthCriterion := do
  let fields ← Fields.object? ["cell", "tolerance_m"] value
  let .string cell ← Fields.field? fields "cell" | none
  return ⟨cell, ← Fields.field? fields "tolerance_m" >>= number?⟩

private def risk? : Value → Option (Option Declaration)
  | .null => some none
  | value => (decodeDeclaration value).map some

def decodeMethod (value : Value) : Option SurveyMethod := do
  let fields ← Fields.object? ["format", "scope", "issued_at", "depth", "extent_tolerance_m2", "joint_risk"] value
  Fields.literal? "geolean-codatum-flood-method/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← Fields.field? fields "issued_at" >>= second?,
    ← Fields.field? fields "depth" >>= Fields.array? depthCriterion?,
    ← Fields.field? fields "extent_tolerance_m2" >>= number?, ← Fields.field? fields "joint_risk" >>= risk?⟩

def conditionalEvents (calibrations : List Calibration) : List SourceIndex :=
  calibrations.flatMap (fun row => row.warrant.failureEvents)

def RiskMatches (calibrations : List Calibration) : Option Declaration → Prop
  | none => conditionalEvents calibrations = []
  | some declared => declared.Valid ∧ declared.uses = conditionalEvents calibrations ∧
    ∀ row ∈ calibrations, row.warrant.Matches declared

instance (calibrations : List Calibration) (risk : Option Declaration) : Decidable (RiskMatches calibrations risk) := by
  cases risk <;> unfold RiskMatches <;> infer_instance

def SurveyMethod.Matches (method : SurveyMethod) (plan : SurveyPlan) : Prop :=
  (method.depth.map DepthCriterion.cell).Nodup ∧
    List.Perm (method.depth.map DepthCriterion.cell) ((plan.cells.filter Cell.compareDepth).map Cell.name) ∧
    0 ≤ method.extentTolerance ∧ ∀ criterion ∈ method.depth, 0 ≤ criterion.tolerance

instance (method : SurveyMethod) (plan : SurveyPlan) : Decidable (method.Matches plan) := by
  unfold SurveyMethod.Matches
  infer_instance

structure CheckedMethod {selected : PlanSelection} {planBytes : Document} {limits : Limits}
    (plan : CheckedPlan selected planBytes limits) (original : Document) (originals : List CalibrationInput) where
  decoded : Decoded decodeMethod original limits
  exact_original : original.Binds selected.method
  scope : decoded.val.scope = selected.scope
  available : decoded.val.issuedAt ≤ selected.adoptedAt
  criteria : decoded.val.Matches plan.decoded.val
  calibrations : CalibrationBatch selected.scope selected.adoptedAt limits plan.decoded.val.patches originals
  risk : RiskMatches calibrations.values decoded.val.risk

inductive MethodFailure
  | originalMismatch
  | methodRejected
  | scopeMismatch
  | lateMethod
  | criteriaMismatch
  | wrongPatchCount
  | calibrationRejected (source : CalibrationFailure)
  | riskMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : MethodFailure) :
    Except MethodFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkCalibrations (scope : SurveyScope) (adoptedAt : ℕ) (limits : Limits) :
    (patches : List Patch) → (inputs : List CalibrationInput) →
      Except MethodFailure (CalibrationBatch scope adoptedAt limits patches inputs)
  | [], [] => .ok .nil
  | patch :: patches, input :: inputs => do
    let one ← (checkCalibration scope adoptedAt patch input.original input.evidence limits).mapError .calibrationRejected
    let tail ← checkCalibrations scope adoptedAt limits patches inputs
    return .cons one tail
  | _, _ => .error .wrongPatchCount

def checkMethod {selected planBytes limits} (plan : CheckedPlan selected planBytes limits) (original : Document)
    (originals : List CalibrationInput) : Except MethodFailure (CheckedMethod plan original originals) := do
  let bound ← require (original.Binds selected.method) .originalMismatch
  let decoded ← (match exact : Fields.decodeBytes decodeMethod original.contents limits with
    | none => .error .methodRejected
    | some found => .ok ⟨found, exact⟩ : Except MethodFailure (Decoded decodeMethod original limits))
  let context ← require (decoded.val.scope = selected.scope) .scopeMismatch
  let time ← require (decoded.val.issuedAt ≤ selected.adoptedAt) .lateMethod
  let targets ← require (decoded.val.Matches plan.decoded.val) .criteriaMismatch
  let calibrations ← checkCalibrations selected.scope selected.adoptedAt limits plan.decoded.val.patches originals
  let risk ← require (RiskMatches calibrations.values decoded.val.risk) .riskMismatch
  return ⟨decoded, bound.down, context.down, time.down, targets.down, calibrations, risk.down⟩

#print axioms CalibrationBatch.complete

end GeoLean.Validation.CoDatumFloodObservation
