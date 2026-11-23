import GeoLean.Validation.CoDatumFloodRun
import GeoLean.Validation.RegisteredAllowanceEvidence

/-! The scope-specific paired calibration preserves the original common
datum basis, ordered residual covariance and separate signed error warrant.
The warrant's observational and probabilistic meanings remain premises. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)
open SharedSystematicConsistency (Band)
open RegisteredAllowanceCriteria (Warrant)
open RegisteredAllowanceOriginals (originalsBind originalsBind_pairwise)

structure Calibration where
  scope : SurveyScope
  support : SourceIndex
  resolution : ℚ
  issuedAt : ℕ
  instruments : Pair SourceIndex
  datumWitness : SourceIndex
  datumLoading : Pair ℚ
  law : SourceIndex
  covariance : CheckedResidualCovariance
  residual : Band
  warrant : Warrant

private def warrant? (value : Value) : Option Warrant := do
  let .object raw := value | none
  let .string kind ← Fields.field? raw "kind" | none
  match kind with
  | "deterministic-signed-band" => do
    let fields ← Fields.object? ["kind", "original"] value
    return .deterministic (← ref? fields "original")
  | "conditional-signed-band" => do
    let fields ← Fields.object? ["kind", "law", "failure_event", "marginal"] value
    return .probabilistic (← ref? fields "law") (← ref? fields "failure_event") (← ref? fields "marginal")
  | _ => none

def decodeCalibration (value : Value) : Option Calibration := do
  let fields ← Fields.object? ["format", "scope", "support", "resolution_m", "issued_at", "water_instrument",
    "bed_instrument", "datum_witness", "water_loading", "bed_loading", "joint_law", "covariance",
    "residual_contrast_m", "contrast_warrant"] value
  Fields.literal? "geolean-codatum-flood-calibration/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "support",
    ← Fields.field? fields "resolution_m" >>= number?, ← Fields.field? fields "issued_at" >>= second?,
    ⟨← ref? fields "water_instrument", ← ref? fields "bed_instrument"⟩, ← ref? fields "datum_witness",
    ⟨← Fields.field? fields "water_loading" >>= number?, ← Fields.field? fields "bed_loading" >>= number?⟩,
    ← ref? fields "joint_law", ← Fields.field? fields "covariance" >>= decodeResidualCovariance,
    ← Fields.field? fields "residual_contrast_m" >>= SharedBiasOriginals.band? 256,
    ← Fields.field? fields "contrast_warrant" >>= warrant?⟩

def Calibration.sameLaw (original : Calibration) : Prop :=
  match original.warrant with
  | .deterministic _ => True
  | .probabilistic named _ _ => original.law = named

instance (original : Calibration) : Decidable original.sameLaw := by
  unfold Calibration.sameLaw
  split <;> infer_instance

def Calibration.evidence (original : Calibration) : List SourceIndex :=
  [original.instruments.water, original.instruments.bed, original.datumWitness, original.law] ++
    match original.warrant with
    | .deterministic witness => [witness]
    | .probabilistic _ event marginal => [event, marginal]

structure CheckedCalibration (scope : SurveyScope) (adoptedAt : ℕ) (patch : Patch)
    (original : Document) (evidence : List Document) (limits : Limits) where
  decoded : Decoded decodeCalibration original limits
  exact_original : original.Binds patch.calibration
  same_patch : decoded.val.scope = scope ∧ decoded.val.support = patch.support ∧
    decoded.val.resolution = patch.resolution
  available : decoded.val.issuedAt ≤ adoptedAt
  equal_loading : decoded.val.datumLoading.water = decoded.val.datumLoading.bed
  signed_bound : decoded.val.residual.1 ≤ decoded.val.residual.2
  exact_law : decoded.val.sameLaw
  exact_evidence : originalsBind evidence decoded.val.evidence = true

inductive CalibrationFailure
  | originalMismatch
  | calibrationRejected
  | patchMismatch
  | lateCalibration
  | unequalDatumLoading
  | intervalRejected
  | lawMismatch
  | originalEvidenceMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : CalibrationFailure) :
    Except CalibrationFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkCalibration (scope : SurveyScope) (adoptedAt : ℕ) (patch : Patch)
    (original : Document) (evidence : List Document) (limits : Limits) :
    Except CalibrationFailure (CheckedCalibration scope adoptedAt patch original evidence limits) := do
  let bound ← require (original.Binds patch.calibration) .originalMismatch
  let decoded ← (match exact : Fields.decodeBytes decodeCalibration original.contents limits with
    | none => .error .calibrationRejected
    | some calibration => .ok ⟨calibration, exact⟩ :
      Except CalibrationFailure (Decoded decodeCalibration original limits))
  let same ← require (decoded.val.scope = scope ∧ decoded.val.support = patch.support ∧
    decoded.val.resolution = patch.resolution) .patchMismatch
  let earlier ← require (decoded.val.issuedAt ≤ adoptedAt) .lateCalibration
  let loading ← require (decoded.val.datumLoading.water = decoded.val.datumLoading.bed) .unequalDatumLoading
  let ownBand ← require (decoded.val.residual.1 ≤ decoded.val.residual.2) .intervalRejected
  let law ← require decoded.val.sameLaw .lawMismatch
  let inputs ← require (originalsBind evidence decoded.val.evidence = true) .originalEvidenceMismatch
  return ⟨decoded, bound.down, same.down, earlier.down, loading.down, ownBand.down, law.down, inputs.down⟩

theorem CheckedCalibration.originals {scope adoptedAt patch original evidence limits}
    (checked : CheckedCalibration scope adoptedAt patch original evidence limits) :
    List.Forall₂ Document.Binds evidence checked.decoded.val.evidence :=
  originalsBind_pairwise checked.exact_evidence

#print axioms CheckedCalibration.originals

end GeoLean.Validation.CoDatumFloodObservation
