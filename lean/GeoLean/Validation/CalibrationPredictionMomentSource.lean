import GeoLean.Validation.CalibrationPredictionStudy
import GeoLean.Validation.CalibrationPredictionMoments

/-! Reopen the original preselected covariance and its exact Gram witness.
The issued contrast variance refers to the same study, release and law. -/
namespace GeoLean.Validation.CalibrationPredictionMomentSource

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded OriginalDocument ref?)
open CalibrationPredictionOriginals (Study)
open CalibrationPredictionMoments (Moments Covariance Factor Meaning)
open CalibratedPredictionComposition (Errors)
open MeasureTheory
open scoped ProbabilityTheory

structure Selection where
  basis : SourceIndex
  report : SourceIndex
  deriving DecidableEq

structure Originals where
  basis : Document
  report : Document

structure Basis where
  law : SourceIndex
  selectionRule : SourceIndex
  availableAt : ℕ
  moments : Moments

private abbrev Object := List (String × Value)

private def rational? (bits : ℕ) (fields : Object) (name : String) : Option ℚ :=
  Fields.field? fields name >>= Fields.rational? bits

private def covariance? (bits : ℕ) (value : Value) : Option Covariance := do
  let fields ← Fields.object? ["bias", "calibration", "prediction", "bias_calibration",
    "bias_prediction", "calibration_prediction"] value
  return ⟨← rational? bits fields "bias", ← rational? bits fields "calibration", ← rational? bits fields "prediction",
    ← rational? bits fields "bias_calibration", ← rational? bits fields "bias_prediction",
    ← rational? bits fields "calibration_prediction"⟩

private def factor? (bits : ℕ) (value : Value) : Option Factor := do
  let fields ← Fields.object? ["weight", "bias", "calibration", "prediction"] value
  return ⟨← rational? bits fields "weight", ← rational? bits fields "bias", ← rational? bits fields "calibration",
    ← rational? bits fields "prediction"⟩

def decodeBasis (bits : ℕ) (value : Value) : Option Basis := do
  let fields ← Fields.object? ["format", "law", "selection_rule", "available_at", "calibration_loading",
    "prediction_loading", "covariance", "factors"] value
  Fields.literal? "geolean-calibration-prediction-covariance/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "law", ← ref? fields "selection_rule",
    ← Fields.natural? (2 ^ 63 - 1) (← Fields.field? fields "available_at"),
    ⟨← rational? bits fields "calibration_loading", ← rational? bits fields "prediction_loading",
      ← covariance? bits (← Fields.field? fields "covariance"), ← Fields.array? (factor? bits) (← Fields.field? fields "factors")⟩⟩

structure Report where
  study : SourceIndex
  release : SourceIndex
  law : SourceIndex
  basis : SourceIndex
  contrastVariance : ℚ

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "study", "release", "law", "basis", "contrast_variance"] value
  Fields.literal? "geolean-calibration-prediction-variance/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "study", ← ref? fields "release", ← ref? fields "law", ← ref? fields "basis",
    ← rational? bits fields "contrast_variance"⟩

structure Certificate (selected : Selection) (study : Study) (studyPins : CalibrationPredictionStudy.Pins)
    (originals : Originals) (limits : Limits) (bits : ℕ) where
  basis : Decoded (decodeBasis bits) originals.basis limits
  report : Decoded (decodeReport bits) originals.report limits
  exact_originals : originals.basis.Binds selected.basis ∧ originals.report.Binds selected.report
  exact_basis : basis.val.law = study.selection.identity.jointLaw ∧
    basis.val.selectionRule = study.selection.identity.selectionRule ∧ basis.val.availableAt ≤ study.frozenAt
  valid : basis.val.moments.Valid
  exact_report : report.val.study = studyPins.study ∧ report.val.release = studyPins.release ∧
    report.val.law = basis.val.law ∧ report.val.basis = selected.basis
  exact_variance : report.val.contrastVariance = basis.val.moments.variance

inductive Failure
  | originalMismatch
  | basisRejected
  | reportRejected
  | scopeMismatch
  | invalidCovariance
  | reportScopeMismatch
  | varianceMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def decode {α : Type} (failure : Failure) (decoder : Value → Option α) (original : Document)
    (limits : Limits) : Except Failure (Decoded decoder original limits) :=
  match exact : Fields.decodeBytes decoder original.contents limits with
  | none => .error failure
  | some doc => .ok ⟨doc, exact⟩

def replay (selected : Selection) (study : Study) (studyPins : CalibrationPredictionStudy.Pins)
    (originals : Originals) (limits : Limits) (bits : ℕ) : Except Failure (Certificate selected study studyPins originals limits bits) := do
  let measured ← require (originals.basis.Binds selected.basis ∧ originals.report.Binds selected.report) .originalMismatch
  let basis ← decode .basisRejected (decodeBasis bits) originals.basis limits
  let report ← decode .reportRejected (decodeReport bits) originals.report limits
  let originalScope ← require (basis.val.law = study.selection.identity.jointLaw ∧
    basis.val.selectionRule = study.selection.identity.selectionRule ∧ basis.val.availableAt ≤ study.frozenAt) .scopeMismatch
  let valid ← require basis.val.moments.Valid .invalidCovariance
  let summaryScope ← require (report.val.study = studyPins.study ∧ report.val.release = studyPins.release ∧
    report.val.law = basis.val.law ∧ report.val.basis = selected.basis) .reportScopeMismatch
  let variance ← require (report.val.contrastVariance = basis.val.moments.variance) .varianceMismatch
  return ⟨basis, report, measured.down, originalScope.down, valid.down, summaryScope.down, variance.down⟩

theorem Certificate.original_documents {selected study studyPins originals limits bits}
    (checked : Certificate selected study studyPins originals limits bits) :
    OriginalDocument (decodeBasis bits) originals.basis limits checked.basis.val ∧
      OriginalDocument (decodeReport bits) originals.report limits checked.report.val :=
  ⟨Fields.decodeBytes_sound checked.basis.property, Fields.decodeBytes_sound checked.report.property⟩

theorem Certificate.contrast_variance {selected study studyPins originals limits bits} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] {errors : Errors Ω}
    (checked : Certificate selected study studyPins originals limits bits)
    (interpretation : Meaning checked.basis.val.moments errors μ) :
    Var[errors.contrast; μ] = (checked.report.val.contrastVariance : ℝ) := by
  rw [checked.exact_variance]
  exact interpretation.contrast_variance

#print axioms Certificate.original_documents
#print axioms Certificate.contrast_variance

end GeoLean.Validation.CalibrationPredictionMomentSource
