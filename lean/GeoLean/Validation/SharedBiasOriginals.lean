import GeoLean.Validation.SharedBiasWorld
import GeoLean.Statistics.StatisticalProgramReplay

/-! Project each original measured interval and residual alongside its
separately selected modeled reading and the exact common calibration. -/
namespace GeoLean.Validation.SharedBiasOriginals

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedSystematicConsistency (Band Reading)
open SharedBiasWitness (Constraint)

structure Scope where
  world : SourceIndex
  group : SourceIndex
  unit : SourceIndex
  deriving DecidableEq

structure ReadingPins where
  prediction : SourceIndex
  observed : SourceIndex
  deriving DecidableEq

structure Calibration where
  group : SourceIndex
  unit : SourceIndex
  bias : Band

structure Prediction where
  scope : Scope
  value : ℚ

structure Measurement where
  scope : Scope
  calibration : SourceIndex
  prediction : SourceIndex
  measured : Band
  residual : Band

structure Document where
  contents : List UInt8
  measured : SourceIndex

def Document.Binds (original : Document) (expected : SourceIndex) : Prop :=
  original.measured = expected ∧ expected.bytes = original.contents.length

instance (original : Document) (expected : SourceIndex) : Decidable (original.Binds expected) := by
  unfold Document.Binds
  infer_instance

private abbrev Obj := List (String × Value)

def ref? (fields : Obj) (name : String) : Option SourceIndex :=
  Fields.field? fields name >>= decodeSourceReference

def band? (bits : ℕ) (value : Value) : Option Band := do
  let fields ← Fields.object? ["lower", "upper"] value
  return ⟨← Fields.rational? bits (← Fields.field? fields "lower"),
    ← Fields.rational? bits (← Fields.field? fields "upper")⟩

def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["world", "group", "unit"] value
  return ⟨← ref? fields "world", ← ref? fields "group", ← ref? fields "unit"⟩

def decodeCalibration (bits : ℕ) (value : Value) : Option Calibration := do
  let fields ← Fields.object? ["format", "group", "unit", "bias"] value
  Fields.literal? "geolean-systematic-calibration/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "group", ← ref? fields "unit", ← band? bits (← Fields.field? fields "bias")⟩

def decodePrediction (bits : ℕ) (value : Value) : Option Prediction := do
  let fields ← Fields.object? ["format", "scope", "value"] value
  Fields.literal? "geolean-systematic-prediction/1" (← Fields.field? fields "format")
  return ⟨← scope? (← Fields.field? fields "scope"), ← Fields.rational? bits (← Fields.field? fields "value")⟩

def decodeMeasurement (bits : ℕ) (value : Value) : Option Measurement := do
  let fields ← Fields.object? ["format", "scope", "calibration", "prediction", "measured", "residual"] value
  Fields.literal? "geolean-systematic-reading/1" (← Fields.field? fields "format")
  return ⟨← scope? (← Fields.field? fields "scope"), ← ref? fields "calibration", ← ref? fields "prediction",
    ← band? bits (← Fields.field? fields "measured"), ← band? bits (← Fields.field? fields "residual")⟩

abbrev Decoded {α : Type} (decode : Value → Option α) (original : Document) (limits : Limits) :=
  {result : α // Fields.decodeBytes decode original.contents limits = some result}

structure CalibrationCertificate (scope : Scope) (approved : SourceIndex) (original : Document)
    (limits : Limits) (bits : ℕ) where
  decoded : Decoded (decodeCalibration bits) original limits
  exact_original : original.Binds approved
  scope_exact : decoded.val.group = scope.group ∧ decoded.val.unit = scope.unit
  ordered : decoded.val.bias.1 ≤ decoded.val.bias.2

def CalibrationCertificate.constraint {scope approved original limits bits}
    (checked : CalibrationCertificate scope approved original limits bits) : Constraint :=
  ⟨approved, checked.decoded.val.bias⟩

structure ReadingOriginals where
  prediction : Document
  observation : Document

def projectReading (prediction : Prediction) (reading : Measurement) : Reading :=
  ⟨prediction.value, reading.measured, reading.residual⟩

structure ReadingCertificate (scope : Scope) (calibration : SourceIndex) (approved : ReadingPins)
    (originals : ReadingOriginals) (limits : Limits) (bits : ℕ) where
  prediction : Decoded (decodePrediction bits) originals.prediction limits
  measurement : Decoded (decodeMeasurement bits) originals.observation limits
  originals_exact : originals.prediction.Binds approved.prediction ∧ originals.observation.Binds approved.observed
  scope_exact : prediction.val.scope = scope ∧ measurement.val.scope = scope
  dependence : measurement.val.prediction = approved.prediction ∧ measurement.val.calibration = calibration
  ordered : (projectReading prediction.val measurement.val).Valid

def ReadingCertificate.slot {scope calibration approved originals limits bits}
    (checked : ReadingCertificate scope calibration approved originals limits bits) : SharedBiasWorld.Slot :=
  ⟨approved.observed, some (projectReading checked.prediction.val checked.measurement.val)⟩

inductive Failure
  | originalMismatch
  | calibrationRejected
  | predictionRejected
  | observedRejected
  | scopeMismatch
  | dependenceMismatch
  | invertedInterval
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def readOriginal {α : Type} (failure : Failure) (decode : Value → Option α) (original : Document)
    (limits : Limits) : Except Failure (Decoded decode original limits) :=
  match exact : Fields.decodeBytes decode original.contents limits with
  | none => .error failure
  | some doc => .ok ⟨doc, exact⟩

def reopenCalibration (scope : Scope) (approved : SourceIndex) (original : Document) (limits : Limits)
    (bits : ℕ) : Except Failure (CalibrationCertificate scope approved original limits bits) := do
  let exact ← require (original.Binds approved) .originalMismatch
  let original ← readOriginal .calibrationRejected (decodeCalibration bits) original limits
  let scopeExact ← require (original.val.group = scope.group ∧ original.val.unit = scope.unit) .scopeMismatch
  let ordered ← require (original.val.bias.1 ≤ original.val.bias.2) .invertedInterval
  return ⟨original, exact.down, scopeExact.down, ordered.down⟩

def reopenReading (scope : Scope) (calibration : SourceIndex) (approved : ReadingPins)
    (originals : ReadingOriginals) (limits : Limits) (bits : ℕ) :
    Except Failure (ReadingCertificate scope calibration approved originals limits bits) := do
  let exact ← require (originals.prediction.Binds approved.prediction ∧ originals.observation.Binds approved.observed)
    .originalMismatch
  let prediction ← readOriginal .predictionRejected (decodePrediction bits) originals.prediction limits
  let measurement ← readOriginal .observedRejected (decodeMeasurement bits) originals.observation limits
  let scopeExact ← require (prediction.val.scope = scope ∧ measurement.val.scope = scope) .scopeMismatch
  let dependencies ← require (measurement.val.prediction = approved.prediction ∧ measurement.val.calibration = calibration)
    .dependenceMismatch
  let ordered ← require (projectReading prediction.val measurement.val).Valid .invertedInterval
  return ⟨prediction, measurement, exact.down, scopeExact.down, dependencies.down, ordered.down⟩

def OriginalDocument {α : Type} (decode : Value → Option α) (original : Document) (limits : Limits)
    (decoded : α) : Prop :=
  ∃ value, Grammar.ByteDocument original.contents value ∧ Grammar.Admissible limits original.contents value ∧
    decode value = some decoded

theorem CalibrationCertificate.original_document {scope approved original limits bits}
    (checked : CalibrationCertificate scope approved original limits bits) :
    OriginalDocument (decodeCalibration bits) original limits checked.decoded.val :=
  Fields.decodeBytes_sound checked.decoded.property

theorem ReadingCertificate.original_documents {scope calibration approved originals limits bits}
    (checked : ReadingCertificate scope calibration approved originals limits bits) :
    OriginalDocument (decodePrediction bits) originals.prediction limits checked.prediction.val ∧
      OriginalDocument (decodeMeasurement bits) originals.observation limits checked.measurement.val :=
  ⟨Fields.decodeBytes_sound checked.prediction.property, Fields.decodeBytes_sound checked.measurement.property⟩

#print axioms CalibrationCertificate.original_document
#print axioms ReadingCertificate.original_documents

end GeoLean.Validation.SharedBiasOriginals
