import GeoLean.Validation.CalibrationPredictionPartition
import GeoLean.Validation.SharedBiasOriginals
import GeoLean.Statistics.StatisticalProgramReplay

/-! Strict bounded study, forecast and held-out record decoders. The
selected study and forecast both precede the observed release. -/
namespace GeoLean.Validation.CalibrationPredictionOriginals

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open CalibrationPredictionPartition (Block Calibration Trial HeldOut Identity Selection Release)
open SharedBiasOriginals (Document Decoded OriginalDocument ref?)

structure Study where
  selection : Selection
  frozenAt : ℕ
  deriving DecidableEq

structure ReleaseDocument where
  release : Release
  study : SourceIndex
  deriving DecidableEq

structure TimedRecord where
  identity : Identity
  block : Block
  source : SourceIndex
  availableAt : ℕ

private def tick? (value : Value) : Option ℕ := Fields.natural? (2 ^ 63 - 1) value

private def identity? (value : Value) : Option Identity := do
  let fields ← Fields.object? ["candidate", "protocol", "selection_rule", "joint_law"] value
  return ⟨← ref? fields "candidate", ← ref? fields "protocol", ← ref? fields "selection_rule", ← ref? fields "joint_law"⟩

private def block? (value : Value) : Option Block := do
  let fields ← Fields.object? ["physical", "support", "bias_group", "dependence"] value
  return ⟨← ref? fields "physical", ← ref? fields "support", ← ref? fields "bias_group",
    ← Fields.array? decodeSourceReference (← Fields.field? fields "dependence")⟩

private def calibration? (value : Value) : Option Calibration := do
  let fields ← Fields.object? ["block", "measurement"] value
  return ⟨← block? (← Fields.field? fields "block"), ← ref? fields "measurement"⟩

private def trial? (value : Value) : Option Trial := do
  let fields ← Fields.object? ["block", "forecast"] value
  return ⟨← block? (← Fields.field? fields "block"), ← ref? fields "forecast"⟩

private def heldOut? (value : Value) : Option HeldOut := do
  let fields ← Fields.object? ["selected", "observation"] value
  return ⟨← trial? (← Fields.field? fields "selected"), ← ref? fields "observation"⟩

def decodeStudy (value : Value) : Option Study := do
  let fields ← Fields.object? ["format", "identity", "frozen_at", "calibration", "trials"] value
  Fields.literal? "geolean-calibration-prediction-composition/1" (← Fields.field? fields "format")
  return ⟨⟨← identity? (← Fields.field? fields "identity"),
    ← Fields.array? calibration? (← Fields.field? fields "calibration"),
    ← Fields.array? trial? (← Fields.field? fields "trials")⟩,
    ← tick? (← Fields.field? fields "frozen_at")⟩

def decodeRelease (value : Value) : Option ReleaseDocument := do
  let fields ← Fields.object? ["format", "identity", "study", "trials"] value
  Fields.literal? "geolean-calibration-prediction-release/1" (← Fields.field? fields "format")
  return ⟨⟨← identity? (← Fields.field? fields "identity"), ← Fields.array? heldOut? (← Fields.field? fields "trials")⟩,
    ← ref? fields "study"⟩

private def decodeTimedRecord (format : String) (value : Value) : Option TimedRecord := do
  let fields ← Fields.object? ["format", "identity", "block", "original", "available_at"] value
  Fields.literal? format (← Fields.field? fields "format")
  return ⟨← identity? (← Fields.field? fields "identity"), ← block? (← Fields.field? fields "block"),
    ← ref? fields "original", ← tick? (← Fields.field? fields "available_at")⟩

def decodeForecast := decodeTimedRecord "geolean-calibration-prediction-forecast/1"
def decodeObservation := decodeTimedRecord "geolean-calibration-prediction-observation/1"

structure TrialOriginals where
  forecast : Document
  forecastPayload : Document
  observation : Document
  observationPayload : Document

structure TrialCertificate (study : Study) (selected : HeldOut) (raw : TrialOriginals) (limits : Limits) where
  forecast : Decoded decodeForecast raw.forecast limits
  observation : Decoded decodeObservation raw.observation limits
  exact_documents : raw.forecast.Binds selected.selected.forecast ∧ raw.observation.Binds selected.observation
  same_study : forecast.val.identity = study.selection.identity ∧ observation.val.identity = study.selection.identity
  same_block : forecast.val.block = selected.selected.block ∧ observation.val.block = selected.selected.block
  chronology : study.frozenAt < observation.val.availableAt ∧ forecast.val.availableAt < observation.val.availableAt
  exact_payloads : raw.forecastPayload.Binds forecast.val.source ∧ raw.observationPayload.Binds observation.val.source
  distinct_records : ([selected.selected.forecast, selected.observation, forecast.val.source, observation.val.source].map
    SourceIndex.digest).Nodup

inductive Failure
  | originalMismatch
  | forecastRejected
  | observationRejected
  | studyMismatch
  | blockMismatch
  | chronologyRejected
  | payloadMismatch
  | overlappingRecord
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def decode {α : Type} (failure : Failure) (decoder : Value → Option α) (original : Document)
    (limits : Limits) : Except Failure (Decoded decoder original limits) :=
  match exact : Fields.decodeBytes decoder original.contents limits with
  | none => .error failure
  | some doc => .ok ⟨doc, exact⟩

def replayTrial (study : Study) (selected : HeldOut) (raw : TrialOriginals) (limits : Limits) :
    Except Failure (TrialCertificate study selected raw limits) := do
  let originals ← require (raw.forecast.Binds selected.selected.forecast ∧ raw.observation.Binds selected.observation) .originalMismatch
  let forecast ← decode .forecastRejected decodeForecast raw.forecast limits
  let observation ← decode .observationRejected decodeObservation raw.observation limits
  let scope ← require (forecast.val.identity = study.selection.identity ∧ observation.val.identity = study.selection.identity)
    .studyMismatch
  let block ← require (forecast.val.block = selected.selected.block ∧ observation.val.block = selected.selected.block) .blockMismatch
  let chronology ← require (study.frozenAt < observation.val.availableAt ∧ forecast.val.availableAt < observation.val.availableAt)
    .chronologyRejected
  let payloads ← require (raw.forecastPayload.Binds forecast.val.source ∧ raw.observationPayload.Binds observation.val.source)
    .payloadMismatch
  let distinct ← require (([selected.selected.forecast, selected.observation, forecast.val.source, observation.val.source].map
    SourceIndex.digest).Nodup) .overlappingRecord
  return ⟨forecast, observation, originals.down, scope.down, block.down, chronology.down, payloads.down, distinct.down⟩

theorem TrialCertificate.original_documents {study selected raw limits}
    (checked : TrialCertificate study selected raw limits) :
    OriginalDocument decodeForecast raw.forecast limits checked.forecast.val ∧
      OriginalDocument decodeObservation raw.observation limits checked.observation.val :=
  ⟨Fields.decodeBytes_sound checked.forecast.property, Fields.decodeBytes_sound checked.observation.property⟩

theorem TrialCertificate.prospective_originals {study selected raw limits}
    (checked : TrialCertificate study selected raw limits) :
    study.frozenAt < checked.observation.val.availableAt ∧ checked.forecast.val.availableAt < checked.observation.val.availableAt ∧
      raw.forecastPayload.Binds checked.forecast.val.source ∧ raw.observationPayload.Binds checked.observation.val.source :=
  ⟨checked.chronology.1, checked.chronology.2, checked.exact_payloads⟩

#print axioms TrialCertificate.original_documents
#print axioms TrialCertificate.prospective_originals

end GeoLean.Validation.CalibrationPredictionOriginals
