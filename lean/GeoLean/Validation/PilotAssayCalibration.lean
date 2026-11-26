import GeoLean.Validation.SharedBiasOriginals
import Mathlib.Tactic.Linarith

/-! Recover a concentration range from one prospectively selected toxin
nondetect. Original reference measurements and the assay law are premises. -/
namespace GeoLean.Validation.PilotAssayCalibration

open GeoLean.General (SourceIndex)
open GeoLean.Wire Set
open SharedBiasOriginals (Document Decoded ref?)

structure Scope where
  specimen : SourceIndex
  support : SourceIndex
  analyte : SourceIndex
  instrument : SourceIndex
  calibration : SourceIndex
  clock : SourceIndex
  deriving DecidableEq

structure Plan where
  scope : Scope
  adoptedAt : ℕ
  cutoff : ℕ
  gain : ℚ
  offset : ℚ
  residualRadius : ℚ
  detectionLimit : ℚ
  concentrationLimit : ℚ
  maxWidth : ℚ

structure Reading where
  scope : Scope
  plan : SourceIndex
  acquiredAt : ℕ
  availableAt : ℕ
  responseUpper : ℚ

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["specimen", "support", "analyte", "unit", "instrument", "calibration", "clock"] value
  Fields.literal? "ug/L" (← Fields.field? fields "unit")
  return ⟨← ref? fields "specimen", ← ref? fields "support", ← ref? fields "analyte",
    ← ref? fields "instrument", ← ref? fields "calibration", ← ref? fields "clock"⟩

structure Selection where
  plan : SourceIndex
  reading : SourceIndex

def decodeSelection (value : Value) : Option Selection := do
  let fields ← Fields.object? ["format", "plan", "reading"] value
  Fields.literal? "scicert-pilot-toxin-assay-request/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "plan", ← ref? fields "reading"⟩

/-- The verifier independently measures the six original scope documents. -/
structure ScopeOriginals where
  specimen : Document
  support : Document
  analyte : Document
  instrument : Document
  calibration : Document
  clock : Document

def ScopeOriginals.Binds (originals : ScopeOriginals) (scope : Scope) : Prop :=
  originals.specimen.Binds scope.specimen ∧ originals.support.Binds scope.support ∧
  originals.analyte.Binds scope.analyte ∧ originals.instrument.Binds scope.instrument ∧
  originals.calibration.Binds scope.calibration ∧ originals.clock.Binds scope.clock

instance (originals : ScopeOriginals) (scope : Scope) : Decidable (originals.Binds scope) := by
  unfold ScopeOriginals.Binds
  infer_instance

def ScopeOriginals.digests (originals : ScopeOriginals) : List String :=
  [originals.specimen.measured.digest, originals.support.measured.digest, originals.analyte.measured.digest,
    originals.instrument.measured.digest, originals.calibration.measured.digest, originals.clock.measured.digest]

private abbrev second? := Fields.natural? (2 ^ 63 - 1)
private abbrev number? := Fields.rational? 256

def decodePlan (value : Value) : Option Plan := do
  let fields ← Fields.object? ["format", "scope", "adopted_at", "review_cutoff", "gain", "offset",
    "residual_radius", "detection_limit", "concentration_limit", "max_width"] value
  Fields.literal? "geolean-pilot-toxin-assay-plan/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← Fields.field? fields "adopted_at" >>= second?,
    ← Fields.field? fields "review_cutoff" >>= second?, ← Fields.field? fields "gain" >>= number?,
    ← Fields.field? fields "offset" >>= number?, ← Fields.field? fields "residual_radius" >>= number?,
    ← Fields.field? fields "detection_limit" >>= number?, ← Fields.field? fields "concentration_limit" >>= number?,
    ← Fields.field? fields "max_width" >>= number?⟩

def decodeReading (value : Value) : Option Reading := do
  let fields ← Fields.object? ["format", "scope", "plan", "kind", "acquired_at", "available_at", "response_upper"] value
  Fields.literal? "geolean-pilot-toxin-assay-nondetect/1" (← Fields.field? fields "format")
  Fields.literal? "nondetect" (← Fields.field? fields "kind")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "plan",
    ← Fields.field? fields "acquired_at" >>= second?, ← Fields.field? fields "available_at" >>= second?,
    ← Fields.field? fields "response_upper" >>= number?⟩

def Plan.band (plan : Plan) : ℚ × ℚ :=
  (max 0 ((-plan.offset - plan.residualRadius) / plan.gain),
   (plan.detectionLimit - plan.offset + plan.residualRadius) / plan.gain)

def Plan.Valid (plan : Plan) : Prop :=
  0 < plan.gain ∧ 0 ≤ plan.residualRadius ∧ 0 < plan.detectionLimit ∧
    0 ≤ plan.concentrationLimit ∧ 0 < plan.maxWidth ∧ plan.band.1 ≤ plan.band.2

instance (plan : Plan) : Decidable plan.Valid := by
  unfold Plan.Valid
  infer_instance

inductive Refusal
  | originalMismatch
  | invalidPlan
  | invalidReading
  | roleMismatch
  | chronology
  | unavailable
  | selectionOriginalMismatch
  | invalidSelection
  | roleAlias
  | scopeOriginalMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Refusal) :
    Except Refusal (PLift condition) :=
  if held : condition then .ok ⟨held⟩ else .error failure

structure Checked (planPin readingPin : SourceIndex) (planRaw readingRaw : Document) (limits : Limits) where
  plan : Decoded decodePlan planRaw limits
  reading : Decoded decodeReading readingRaw limits
  exactOriginals : planRaw.Binds planPin ∧ readingRaw.Binds readingPin
  valid : plan.val.Valid
  sameRole : reading.val.plan = planPin ∧ reading.val.scope = plan.val.scope ∧
    reading.val.responseUpper = plan.val.detectionLimit
  chronology : plan.val.adoptedAt < reading.val.acquiredAt ∧ reading.val.acquiredAt ≤ reading.val.availableAt
  available : reading.val.availableAt ≤ plan.val.cutoff

def check (planPin readingPin : SourceIndex) (planRaw readingRaw : Document) (limits : Limits) :
    Except Refusal (Checked planPin readingPin planRaw readingRaw limits) := do
  let original ← require (planRaw.Binds planPin ∧ readingRaw.Binds readingPin) .originalMismatch
  let plan ← (match decoded : Fields.decodeBytes decodePlan planRaw.contents limits with
    | none => .error .invalidPlan
    | some value => .ok ⟨value, decoded⟩ : Except Refusal (Decoded decodePlan planRaw limits))
  let reading ← (match decoded : Fields.decodeBytes decodeReading readingRaw.contents limits with
    | none => .error .invalidReading
    | some value => .ok ⟨value, decoded⟩ : Except Refusal (Decoded decodeReading readingRaw limits))
  let valid ← require plan.val.Valid .invalidPlan
  let role ← require (reading.val.plan = planPin ∧ reading.val.scope = plan.val.scope ∧
    reading.val.responseUpper = plan.val.detectionLimit) .roleMismatch
  let chronology ← require (plan.val.adoptedAt < reading.val.acquiredAt ∧
    reading.val.acquiredAt ≤ reading.val.availableAt) .chronology
  let available ← require (reading.val.availableAt ≤ plan.val.cutoff) .unavailable
  return ⟨plan, reading, original.down, valid.down, role.down, chronology.down, available.down⟩

structure SelectedChecked (requestPin : SourceIndex) (request planRaw readingRaw : Document)
    (originals : ScopeOriginals) (limits : Limits) where
  selection : Decoded decodeSelection request limits
  exactRequest : request.Binds requestPin
  nondetect : Checked selection.val.plan selection.val.reading planRaw readingRaw limits
  exactScope : originals.Binds nondetect.plan.val.scope
  separateRoles :
    ([requestPin.digest, selection.val.plan.digest, selection.val.reading.digest] ++ originals.digests).Nodup

/-- Select the exact request and every original role before returning the
    conditional assay result. Authentication of bytes and laboratory release
    remains with the verifier that supplies the measured documents. -/
def checkSelected (requestPin : SourceIndex) (request planRaw readingRaw : Document)
    (originals : ScopeOriginals) (limits : Limits) :
    Except Refusal (SelectedChecked requestPin request planRaw readingRaw originals limits) := do
  let exactRequest ← require (request.Binds requestPin) .selectionOriginalMismatch
  let selection ← (match decoded : Fields.decodeBytes decodeSelection request.contents limits with
    | none => .error .invalidSelection
    | some value => .ok ⟨value, decoded⟩ : Except Refusal (Decoded decodeSelection request limits))
  let separateRoles ← require
    (([requestPin.digest, selection.val.plan.digest, selection.val.reading.digest] ++ originals.digests).Nodup)
    .roleAlias
  let nondetect ← check selection.val.plan selection.val.reading planRaw readingRaw limits
  let exactScope ← require (originals.Binds nondetect.plan.val.scope) .scopeOriginalMismatch
  return ⟨selection, exactRequest.down, nondetect, exactScope.down, separateRoles.down⟩

theorem SelectedChecked.sourceContext {requestPin request planRaw readingRaw originals limits}
    (checked : SelectedChecked requestPin request planRaw readingRaw originals limits) :
    (∃ value, Grammar.ByteDocument request.contents value ∧ Grammar.Admissible limits request.contents value ∧
      decodeSelection value = some checked.selection.val) ∧
    request.Binds requestPin ∧ planRaw.Binds checked.selection.val.plan ∧
    readingRaw.Binds checked.selection.val.reading ∧ originals.Binds checked.nondetect.plan.val.scope ∧
    ([requestPin.digest, checked.selection.val.plan.digest, checked.selection.val.reading.digest] ++
      originals.digests).Nodup :=
  ⟨Fields.decodeBytes_sound checked.selection.property, checked.exactRequest,
    checked.nondetect.exactOriginals.1, checked.nondetect.exactOriginals.2, checked.exactScope,
    checked.separateRoles⟩

/-- The independently adopted observation operator bounds the signed
residual and identifies the nondetect with a closed response range. -/
structure Fits (plan : Plan) (reading : Reading) (concentration residual : ℝ) : Prop where
  nonnegative : 0 ≤ concentration
  residualBound : residual ∈ Icc (-(plan.residualRadius : ℝ)) (plan.residualRadius : ℝ)
  response : (plan.gain : ℝ) * concentration + (plan.offset : ℝ) + residual ∈ Icc 0 (reading.responseUpper : ℝ)

theorem Checked.concentration_in_band {planPin readingPin planRaw readingRaw limits}
    (checked : Checked planPin readingPin planRaw readingRaw limits) {concentration residual : ℝ}
    (fits : Fits checked.plan.val checked.reading.val concentration residual) :
    concentration ∈ Icc (checked.plan.val.band.1 : ℝ) (checked.plan.val.band.2 : ℝ) := by
  have positive : (0 : ℝ) < checked.plan.val.gain := by exact_mod_cast checked.valid.1
  have responseUpper : (checked.reading.val.responseUpper : ℝ) = (checked.plan.val.detectionLimit : ℝ) := by
    exact_mod_cast checked.sameRole.2.2
  rcases fits with ⟨nonnegative, ⟨residualLower, residualUpper⟩, ⟨measuredLower, measuredUpper⟩⟩
  rw [responseUpper] at measuredUpper
  simp only [Plan.band, mem_Icc, Rat.cast_max, Rat.cast_zero, max_le_iff,
    Rat.cast_div, Rat.cast_sub, Rat.cast_neg, Rat.cast_add]
  refine ⟨⟨nonnegative, (div_le_iff₀ positive).2 ?_⟩, (le_div_iff₀ positive).2 ?_⟩
  · rw [mul_comm concentration]
    linarith only [measuredLower, residualUpper]
  · rw [mul_comm concentration]
    linarith only [measuredUpper, residualLower]

inductive Decision
  | within
  | adverse
  | unresolved
  deriving DecidableEq, Repr

def Plan.decision (plan : Plan) : Decision :=
  if plan.concentrationLimit < plan.band.1 then .adverse
  else if plan.band.2 - plan.band.1 ≤ plan.maxWidth ∧ plan.band.2 ≤ plan.concentrationLimit then .within
  else .unresolved

theorem Checked.within_sound {planPin readingPin planRaw readingRaw limits}
    (checked : Checked planPin readingPin planRaw readingRaw limits) {concentration residual : ℝ}
    (fits : Fits checked.plan.val checked.reading.val concentration residual)
    (decision : checked.plan.val.decision = .within) :
    concentration ≤ (checked.plan.val.concentrationLimit : ℝ) ∧
      checked.plan.val.band.2 - checked.plan.val.band.1 ≤ checked.plan.val.maxWidth := by
  unfold Plan.decision at decision
  split at decision
  · contradiction
  · split at decision
    next acceptable =>
      exact ⟨(checked.concentration_in_band fits).2.trans (by exact_mod_cast acceptable.2), acceptable.1⟩
    · contradiction

theorem Checked.adverse_sound {planPin readingPin planRaw readingRaw limits}
    (checked : Checked planPin readingPin planRaw readingRaw limits) {concentration residual : ℝ}
    (fits : Fits checked.plan.val checked.reading.val concentration residual)
    (decision : checked.plan.val.decision = .adverse) :
    (checked.plan.val.concentrationLimit : ℝ) < concentration := by
  unfold Plan.decision at decision
  split at decision
  next exceeded =>
    exact lt_of_lt_of_le (by exact_mod_cast exceeded) (checked.concentration_in_band fits).1
  · split at decision <;> contradiction

#print axioms SelectedChecked.sourceContext
#print axioms Checked.concentration_in_band
#print axioms Checked.within_sound
#print axioms Checked.adverse_sound

end GeoLean.Validation.PilotAssayCalibration
