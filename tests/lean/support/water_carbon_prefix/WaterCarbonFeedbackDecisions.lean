import GeoLean.Coupling.WaterCarbonFeedbackDecision

namespace GeoLean.WaterCarbonFeedbackDecisionFixture

open GeoLean.Coupling.WaterCarbonFeedback
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)

private def initial : InitialPair := ⟨(10, 10), (7, 7), (12, 12), (7, 7)⟩

private def criteria : FeedbackCriteria :=
  ⟨(19 / 2, 21 / 2), (27 / 4, 29 / 4), (3 / 2, 5 / 2), 1 / 4, 2, 7, 4⟩

private def baseline : Endpoint (Fin 2) :=
  ⟨(10, 11), fun channel => if channel.val = 0 then 4 else 7⟩

private def changed : Endpoint (Fin 2) :=
  ⟨(14, 16), fun channel => if channel.val = 0 then 4 else 5⟩

private def observation : Band := pairedBand baseline changed

private def prediction : Band := (4, 5)

theorem matching_pair_at_threshold_passes :
    observation = (1, 8) ∧
    absoluteErrorBand (4, 4) observation = (0, 4) ∧
    absoluteErrorBand prediction observation = (0, 4) ∧
    responseDecision initial criteria observation 4 (some prediction) = .within := by
  decide +kernel

theorem both_realized_errors_bounded {field model : ℝ}
    (observed : field ∈ realBand observation) (modeled : model ∈ realBand prediction) :
    |field - model| ≤ 4 ∧ |field - 4| ≤ 4 :=
  responseDecision_within_sound initial criteria observation prediction 4 observed modeled
    matching_pair_at_threshold_passes.2.2.2

theorem disjoint_peer_drift_rejected :
    responseDecision {initial with changedPeer := (8, 8)} criteria observation 4 (some prediction) = .rejected := by
  decide +kernel

theorem candidate_error_rejects_without_a_model :
    absoluteErrorBand (13, 13) observation = (5, 12) ∧
    responseDecision initial criteria observation 13 none = .rejected := by
  decide +kernel

theorem far_model_rejected_with_near_candidate :
    responseDecision initial criteria observation 4 (some (14, 15)) = .rejected := by
  decide +kernel

theorem wide_observation_or_missing_prediction_stays_open :
    responseDecision initial {criteria with maximumObservationWidth := 6} observation 4 (some prediction) =
      .unresolved ∧ responseDecision initial criteria observation 4 none = .unresolved := by
  decide +kernel

theorem overlapping_peer_drift_stays_open :
    responseDecision {initial with changedPeer := (7, 15 / 2)} criteria observation 4 (some prediction) =
      .unresolved := by
  decide +kernel

#print axioms GeoLean.Coupling.WaterCarbonFeedback.absoluteErrorBand_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedback.compareBand_sound
#print axioms GeoLean.Coupling.WaterCarbonFeedback.responseDecision_within_gates
#print axioms GeoLean.Coupling.WaterCarbonFeedback.responseDecision_within_sound
#print axioms matching_pair_at_threshold_passes
#print axioms both_realized_errors_bounded
#print axioms disjoint_peer_drift_rejected
#print axioms candidate_error_rejects_without_a_model
#print axioms far_model_rejected_with_near_candidate
#print axioms wide_observation_or_missing_prediction_stays_open
#print axioms overlapping_peer_drift_stays_open

end GeoLean.WaterCarbonFeedbackDecisionFixture
