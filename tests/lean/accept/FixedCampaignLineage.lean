import GeoLean.RecordedRun.FixedCampaign

namespace GeoLean.FixedCampaignFixture

open GeoLean.RecordedRun.FixedCampaign

set_option maxRecDepth 10000

private def header : Header := ⟨"protocol", "generation", "f", "c", "q", 3, 0, 1, 2, 12, 18⟩

private def fit : Row :=
  ⟨⟨0, "spec0", "source0", .fit⟩,
   ⟨"run0", "event0", "protocol", "generation", 0, "spec0", 3, 10⟩,
   ⟨"exposure0", "run0", "event0", "generation", "source0", [], 6, 7, 20⟩,
   ⟨"feedback0", "run0", "exposure0", "reward0", .completed, 12, 13, 30⟩⟩

private def calibration : Row :=
  ⟨⟨1, "spec1", "source1", .calibration⟩,
   ⟨"run1", "event1", "protocol", "generation", 1, "spec1", 4, 10⟩,
   ⟨"exposure1", "run1", "event1", "generation", "source1", [], 8, 9, 20⟩,
   ⟨"feedback1", "run1", "exposure1", "reward1", .failed, 14, 15, 30⟩⟩

private def confirmation : Row :=
  ⟨⟨2, "spec2", "source2", .confirmation⟩,
   ⟨"run2", "event2", "protocol", "generation", 2, "spec2", 5, 10⟩,
   ⟨"exposure2", "run2", "event2", "generation", "source2", [], 10, 11, 20⟩,
   ⟨"feedback2", "run2", "exposure2", "reward2", .aborted, 16, 17, 30⟩⟩

private def packet (rows : List Row) : Campaign := ⟨header, rows⟩

private def original := packet [fit, calibration, confirmation]

theorem complete_with_failed_and_aborted : original.Valid := by decide +kernel

theorem one_credit : completedRewards original.header original.rows [] = {"reward0"} := by decide +kernel

theorem source_withdrawal : completedRewards original.header original.rows ["source0"] = ∅ := by decide +kernel

theorem missing_failure_refused : ¬ (packet [fit, confirmation]).Valid := by decide +kernel

private def repeatedReward : Row := {confirmation with outcome.reward := fit.outcome.reward}
private def derivedSource : Row := {confirmation with exposure.parents := [fit.sample.observation]}
private def reusedObservation : Row := {confirmation with
  sample.observation := fit.sample.observation, exposure.source := fit.exposure.source}
private def prematureFeedback : Row := {confirmation with
  exposure.sequence := confirmation.outcome.lineageSequence, outcome.lineageSequence := confirmation.exposure.sequence}

theorem repeated_reward_refused : ¬ (packet [fit, calibration, repeatedReward]).Valid := by decide +kernel
theorem derived_source_refused : ¬ (packet [fit, calibration, derivedSource]).Valid := by decide +kernel
theorem reused_observation_refused : ¬ (packet [fit, calibration, reusedObservation]).Valid := by decide +kernel
theorem premature_feedback_refused : ¬ (packet [fit, calibration, prematureFeedback]).Valid := by decide +kernel

private def interleaved : Campaign :=
  ⟨{header with firstFeedback := 10},
    [{fit with outcome.lineageSequence := 10, outcome.sequence := 11}, calibration,
      {confirmation with exposure.lineageSequence := 12, exposure.sequence := 13}]⟩

theorem retained_boundary_accepted : original.FeedbackBoundary := by decide +kernel

theorem interleaved_feedback_refused : interleaved.Valid ∧ ¬ interleaved.FeedbackBoundary := by decide +kernel

private def afterWitness (row : Row) : Row := {row with
  exposure.lineageSequence := row.exposure.lineageSequence + 1
  exposure.sequence := row.exposure.sequence + 1
  outcome.lineageSequence := row.outcome.lineageSequence + 1
  outcome.sequence := row.outcome.sequence + 1}

private def witnessed : WitnessedCampaign :=
  ⟨⟨{header with firstFeedback := 13, sealed := 19}, [fit, calibration, confirmation].map afterWitness⟩, 6⟩

private def lateWitness : WitnessedCampaign :=
  let early := {afterWitness fit with exposure.lineageSequence := 6, exposure.sequence := 7}
  ⟨{witnessed.campaign with rows := [early, afterWitness calibration, afterWitness confirmation]}, 8⟩

theorem witnessed_profile_accepted : witnessed.Valid := by decide +kernel

theorem witness_alias_refused : ¬ ({witnessed with witnessSequence := 5} : WitnessedCampaign).Valid := by decide +kernel

theorem late_witness_refused : lateWitness.campaign.ValidWithAudit [lateWitness.witnessSequence] ∧
    ¬ lateWitness.Valid := by decide +kernel

#print axioms complete_with_failed_and_aborted
#print axioms one_credit
#print axioms source_withdrawal
#print axioms missing_failure_refused
#print axioms repeated_reward_refused
#print axioms derived_source_refused
#print axioms reused_observation_refused
#print axioms premature_feedback_refused
#print axioms retained_boundary_accepted
#print axioms interleaved_feedback_refused
#print axioms witnessed_profile_accepted
#print axioms witness_alias_refused
#print axioms late_witness_refused

end GeoLean.FixedCampaignFixture
