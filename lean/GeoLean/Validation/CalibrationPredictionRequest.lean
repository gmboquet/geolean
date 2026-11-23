import GeoLean.Validation.CalibrationPredictionEmpirical
import GeoLean.Validation.CalibrationPredictionPhysical
import GeoLean.Validation.CalibrationPredictionMomentSource

/-! Original selection and mathematical criteria for the paired
calibration and prediction report. -/
namespace GeoLean.Validation.CalibrationPredictionRequest

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (ref?)
open CalibratedPredictionRisk (Budget Roles)
open DiscrepancyTransferDocument (quantity? profile?)

structure Request where
  study : CalibrationPredictionStudy.Pins
  empirical : CalibrationPredictionEmpirical.Selection
  physical : CalibrationPredictionPhysical.Selection
  covariance : CalibrationPredictionMomentSource.Selection
  budget : Budget
  maximumError : ℚ
  minimumCoverage : ℚ
  deriving DecidableEq

def Request.Valid (selected : Request) : Prop :=
  selected.budget.Valid ∧ 0 ≤ selected.maximumError ∧ 0 ≤ selected.minimumCoverage ∧ selected.minimumCoverage ≤ 1

instance (selected : Request) : Decidable selected.Valid := by
  unfold Request.Valid
  infer_instance

inductive Status
  | withinRequirements
  | unresolved
  deriving DecidableEq, Repr

structure Projection where
  upper : ℚ
  coverage : ℚ
  contrastVariance : ℚ
  status : Status
  deriving DecidableEq

def Request.projection (selected : Request) (coverage variance : ℚ) : Projection :=
  ⟨selected.budget.total, coverage, variance,
    if selected.budget.total ≤ selected.maximumError ∧ selected.minimumCoverage ≤ coverage then .withinRequirements else .unresolved⟩

theorem Request.requirements_iff (selected : Request) (coverage variance : ℚ) :
    (selected.projection coverage variance).status = .withinRequirements ↔
      selected.budget.total ≤ selected.maximumError ∧ selected.minimumCoverage ≤ coverage := by
  by_cases valid : selected.budget.total ≤ selected.maximumError ∧ selected.minimumCoverage ≤ coverage <;>
    simp [Request.projection, valid]

private abbrev Object := List (String × Value)

private def rational? (bits : ℕ) (fields : Object) (name : String) : Option ℚ :=
  Fields.field? fields name >>= Fields.rational? bits

private def study? (value : Value) : Option CalibrationPredictionStudy.Pins := do
  let fields ← Fields.object? ["study", "release"] value
  return ⟨← ref? fields "study", ← ref? fields "release"⟩

private def roles? (value : Value) : Option Roles := do
  let fields ← Fields.object? ["calibration", "contrast", "eligibility"] value
  return ⟨← ref? fields "calibration", ← ref? fields "contrast", ← ref? fields "eligibility"⟩

private def empirical? (bits : ℕ) (value : Value) : Option CalibrationPredictionEmpirical.Selection := do
  let fields ← Fields.object? ["request", "report", "roles", "maximum_risk"] value
  return ⟨← ref? fields "request", ← ref? fields "report", ← roles? (← Fields.field? fields "roles"),
    ← rational? bits fields "maximum_risk"⟩

private def physical? (bits : ℕ) (value : Value) : Option CalibrationPredictionPhysical.Selection := do
  let fields ← Fields.object? ["request", "report", "quantity", "target"] value
  return ⟨← ref? fields "request", ← ref? fields "report", ← quantity? (← Fields.field? fields "quantity"),
    ← profile? bits (← Fields.field? fields "target")⟩

private def covariance? (value : Value) : Option CalibrationPredictionMomentSource.Selection := do
  let fields ← Fields.object? ["basis", "report"] value
  return ⟨← ref? fields "basis", ← ref? fields "report"⟩

private def budget? (bits : ℕ) (value : Value) : Option Budget := do
  let fields ← Fields.object? ["calibration", "contrast", "physical"] value
  return ⟨← rational? bits fields "calibration", ← rational? bits fields "contrast", ← rational? bits fields "physical"⟩

def decodeRequest (bits : ℕ) (value : Value) : Option Request := do
  let fields ← Fields.object? ["format", "study", "empirical", "physical", "covariance", "budget",
    "maximum_error", "minimum_coverage"] value
  Fields.literal? "geolean-calibration-prediction-request/1" (← Fields.field? fields "format")
  return ⟨← study? (← Fields.field? fields "study"), ← empirical? bits (← Fields.field? fields "empirical"),
    ← physical? bits (← Fields.field? fields "physical"), ← covariance? (← Fields.field? fields "covariance"),
    ← budget? bits (← Fields.field? fields "budget"), ← rational? bits fields "maximum_error",
    ← rational? bits fields "minimum_coverage"⟩

structure Report where
  request : SourceIndex
  result : Projection

private def status? : Value → Option Status
  | .string "within-requirements" => some .withinRequirements
  | .string "unresolved" => some .unresolved
  | _ => none

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "request", "upper", "coverage", "contrast_variance", "conditional"] value
  Fields.literal? "geolean-calibration-prediction-result/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "request", ⟨← rational? bits fields "upper", ← rational? bits fields "coverage",
    ← rational? bits fields "contrast_variance", ← status? (← Fields.field? fields "conditional")⟩⟩

#print axioms Request.requirements_iff

end GeoLean.Validation.CalibrationPredictionRequest
