import GeoLean.Coupling.WaterCarbonFeedbackResponse

/-! Compare each model response with the calibrated readings for that same
registered control. Authority and calibration coverage remain premises
from the host's independently selected originals. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackField

open GeoLean.Coupling.WaterCarbonFeedback
  (InitialPair FeedbackCriteria absoluteErrorBand absoluteErrorBand_sound responseDecision
    responseDecision_within_sound responseDecision_rejected_gates)
open GeoLean.Coupling.WaterCarbonFeedbackResponse (actualResponse changedRole)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Registered RealPoint)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked)
open GeoLean.Coupling.WaterCarbonFeedbackStock (State Trial)
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)

def selectedTrial (water carbon : Trial) : State → Trial
  | .water => water
  | .carbon => carbon

/-- Both readings use the same normalized calibration channels in their
host-approved order, so the certified difference preserves cancellation. -/
structure Readings (trial : Trial) where
  before : ℝ
  after : ℝ
  shared : Fin trial.approved.basis.length → ℝ
  beforeEnclosed : before ∈ realBand trial.field.projected.baseline.reading
  afterEnclosed : after ∈ realBand trial.field.projected.changed.reading
  normalized : ∀ channel, |shared channel| ≤ 1

noncomputable def Readings.response {trial : Trial} (readings : Readings trial) : ℝ :=
  trial.field.projected.changed.realized readings.after readings.shared -
    trial.field.projected.baseline.realized readings.before readings.shared

theorem Readings.response_enclosed {trial : Trial} (readings : Readings trial) :
    readings.response ∈ realBand trial.field.projected.observed :=
  trial.field.observation_sound readings.beforeEnclosed readings.afterEnclosed readings.shared readings.normalized

structure Review where
  model : WaterCarbonFeedbackResponse.Review
  initial : InitialPair
  criteria : FeedbackCriteria
  observation : Band

def Review.measurementDecision (review : Review) : Decision :=
  responseDecision review.initial review.criteria review.observation review.model.candidate review.model.enclosure

private def combine : Decision → Decision → Decision
  | .rejected, _ | _, .rejected => .rejected
  | .within, .within => .within
  | _, _ => .unresolved

private theorem combine_within {first second : Decision} :
    combine first second = .within ↔ first = .within ∧ second = .within := by
  cases first <;> cases second <;> decide

def Review.decision (review : Review) : Decision :=
  combine review.model.decision review.measurementDecision

def review {water carbon original} (registered : Registered water carbon original) (control : State) :
    Review :=
  let trial := selectedTrial water carbon control
  let field := trial.field.projected
  ⟨WaterCarbonFeedbackResponse.review registered control, field.initial,
    field.criteria trial.model.operands.controlOpening trial.model.operands.peerOpening, field.observed⟩

def pairDecision {water carbon original} (registered : Registered water carbon original) : Decision :=
  combine (review registered .water).decision (review registered .carbon).decision

theorem pair_within {water carbon original} {registered : Registered water carbon original}
    (within : pairDecision registered = .within) :
    (review registered .water).decision = .within ∧ (review registered .carbon).decision = .within :=
  combine_within.mp within

def ResponseBounds {water carbon original} (registered : Registered water carbon original) (control : State)
    (readings : Readings (selectedTrial water carbon control)) (baseline changed : ℝ → RealPoint) : Prop :=
  let result := review registered control
  let prediction := actualResponse registered control baseline changed
  prediction ∈ realBand result.model.required ∧
    |readings.response - prediction| ≤ (result.criteria.maximumResponseError : ℝ) ∧
    |readings.response - (result.model.candidate : ℝ)| ≤ (result.criteria.maximumResponseError : ℝ)

theorem review_within_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {control : State}
    (readings : Readings (selectedTrial water carbon control)) {baseline changed : ℝ → RealPoint}
    (base : registered.Solution .baseline baseline) (other : registered.Solution (changedRole control) changed)
    (within : (review registered control).decision = .within) :
    ResponseBounds registered control readings baseline changed := by
  obtain ⟨modelWithin, measurementWithin⟩ := combine_within.mp within
  let result := review registered control
  change result.measurementDecision = .within at measurementWithin
  cases enclosure : result.model.enclosure with
  | none =>
      unfold Review.measurementDecision at measurementWithin
      rw [enclosure] at measurementWithin
      unfold responseDecision at measurementWithin
      dsimp only at measurementWithin
      split at measurementWithin <;> contradiction
  | some band =>
      have modeled :=
        (WaterCarbonFeedbackResponse.review_enclosure_sound stability enclosure).2 baseline changed base other
      have observed : readings.response ∈ realBand result.observation := readings.response_enclosed
      unfold Review.measurementDecision at measurementWithin
      rw [enclosure] at measurementWithin
      exact ⟨(WaterCarbonFeedbackResponse.review_decision_sound stability base other).1 modelWithin,
        responseDecision_within_sound _ _ _ _ _ observed modeled measurementWithin⟩

theorem pair_within_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) (waterReadings : Readings water) (carbonReadings : Readings carbon)
    {baseline wet stock : ℝ → RealPoint} (base : registered.Solution .baseline baseline)
    (waterPath : registered.Solution .changedWater wet) (carbonPath : registered.Solution .changedCarbon stock)
    (within : pairDecision registered = .within) :
    ResponseBounds registered .water waterReadings baseline wet ∧
    ResponseBounds registered .carbon carbonReadings baseline stock :=
  let pair := pair_within within
  ⟨review_within_sound stability (control := .water) waterReadings base waterPath pair.1,
   review_within_sound stability (control := .carbon) carbonReadings base carbonPath pair.2⟩

theorem measurement_rejected_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {control : State}
    (readings : Readings (selectedTrial water carbon control))
    (rejected : (review registered control).measurementDecision = .rejected) :
    let result := review registered control
    let limit : ℝ := result.criteria.maximumResponseError
    (result.initial.checks result.criteria).contains .rejected = true ∨
    limit < |readings.response - (result.model.candidate : ℝ)| ∨
    ∃ band, result.model.enclosure = some band ∧
      ∀ baseline changed, registered.Solution .baseline baseline →
        registered.Solution (changedRole control) changed →
        limit < |readings.response - actualResponse registered control baseline changed| := by
  let result := review registered control
  have observed : readings.response ∈ realBand result.observation := readings.response_enclosed
  rcases responseDecision_rejected_gates _ _ _ _ _ rejected with opening | candidate | ⟨band, enclosure, modeled⟩
  · exact Or.inl opening
  · have limit : (result.criteria.maximumResponseError : ℝ) <
        ((absoluteErrorBand (result.model.candidate, result.model.candidate) result.observation).1 : ℚ) := by
      exact_mod_cast candidate
    have error := absoluteErrorBand_sound (result.model.candidate, result.model.candidate) result.observation
      ⟨le_rfl, le_rfl⟩ observed
    exact Or.inr (Or.inl (limit.trans_le error.1))
  · refine Or.inr (Or.inr ⟨band, enclosure, fun baseline changed base other => ?_⟩)
    have limit : (result.criteria.maximumResponseError : ℝ) <
        ((absoluteErrorBand band result.observation).1 : ℚ) := by
      exact_mod_cast modeled
    have prediction :=
      (WaterCarbonFeedbackResponse.review_enclosure_sound stability enclosure).2 baseline changed base other
    exact limit.trans_le (absoluteErrorBand_sound band result.observation prediction observed).1

end GeoLean.Coupling.WaterCarbonFeedbackField
