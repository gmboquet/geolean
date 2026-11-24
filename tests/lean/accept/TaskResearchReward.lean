import GeoLean.General.AuthorityEffects

namespace GeoLean.TaskResearchRewardFixture

open GeoLean.General

private def taskPin : SourceIndex :=
  ⟨"sha256:341614384e9cfbd01964a0c88a25e8ef993ce1ce7feade3ca50d44d8a69a1988", 36⟩
private def rejectionPin : SourceIndex :=
  ⟨"sha256:1fcdba7c8eef2755695312340fdd52a0920505b548e79ca5bef35d63372d8895", 36⟩
private def widePin : SourceIndex :=
  ⟨"sha256:1d702eb6d55f46ce9894c4525920b52744ebcc506fa6b35b3c85d8092fd17ee0", 39⟩
private def revisedPin : SourceIndex :=
  ⟨"sha256:f065582d04c307e05a0e448f33813971bc288fce79894af0e60b98e7a3881a46", 49⟩
private def proposal : SourceIndex :=
  ⟨"sha256:023b679eb44c6d8eae9f329b81e44e69fc544128ca82d60bf134355d22118324", 42⟩
private def utilityModel : SourceIndex :=
  ⟨"sha256:186c919f932bbaa123d8c78867ebd87952b18c65f74c4b7b99f310b82226c245", 42⟩
private def baselineRecord : SourceIndex :=
  ⟨"sha256:0f17fb0460ec1a0aab67cf4f1bfcd0355127354b88c705506004225516ea4aee", 45⟩
private def independentRecord : SourceIndex :=
  ⟨"sha256:7cc9c58bb4680547afed42f54c0538c4f9dfd6181379ffb656ca715a785aa6c3", 48⟩

private def schedule (task : SourceIndex) : ResearchRewardPolicy :=
  ⟨task, 0, 10, 2, 9, 7, 8, 6, 1⟩

private def originalReading (model : Nat) : Nat := if model < 2 then 5 else 9
private def originalObservation (model : Nat) : Bool := originalReading model == 5
private def targetValue (model : Nat) : ℚ := if model = 0 then 3 else if model = 1 then 4 else 9

private def task : FiniteResearchTask Nat :=
  ⟨⟨taskPin, [0, 1, 2], [originalObservation], targetValue⟩,
    fun model => decide (targetValue model ≤ 3)⟩

private def rejectionTask : FiniteResearchTask Nat :=
  ⟨{task.target with source := rejectionPin}, fun model => model == 2⟩

private def wideTask : FiniteResearchTask Nat :=
  ⟨⟨widePin, [0, 1, 2], [originalObservation], fun model => if model = 0 then 0 else 10⟩,
    fun _ => true⟩

private def revisedTask : FiniteResearchTask Nat :=
  {task with target := {task.target with
    source := revisedPin
    assumptions := [originalObservation, fun model => model == 1]}}

private def creditValue (result : Option ResearchCredit) : Option (ResearchOutcome × ℚ) :=
  result.map fun credit => (credit.outcome, credit.utility)

private def planned : ResearchMeasurementEvidence :=
  ⟨taskPin, proposal, .planned utilityModel (1 / 4) 6 2 2 (1 / 4)⟩

private def observed : ResearchMeasurementEvidence :=
  ⟨taskPin, proposal, .observed baselineRecord independentRecord 2 4 (1 / 2)⟩

theorem original_worlds_have_equal_readings_and_distinct_targets :
    originalReading 0 = originalReading 1 ∧ task.target.admittedStates = [0, 1] ∧
      task.target.values = [3, 4] := by decide +kernel

theorem counterexample_rejection_set_and_abstention_score_distinctly :
    creditValue ((schedule taskPin).score task (.counterexample 1)) = some (.counterexample, 8) ∧
    creditValue ((schedule rejectionPin).score rejectionTask .rejection) = some (.rejection, 6) ∧
    creditValue ((schedule taskPin).score task (.identifiedSet 3 4)) = some (.identifiedSet, 7) ∧
    creditValue ((schedule widePin).score wideTask .abstain) = some (.abstention, 1) := by decide +kernel

theorem selected_distinguishing_reading_supports_point :
    revisedTask.target.values = [4] ∧
      creditValue ((schedule revisedPin).score revisedTask (.point 4)) = some (.point, 9) := by decide +kernel

theorem planned_and_observed_utility_are_exact_and_distinct :
    ResearchMeasurementEvidence.credit taskPin proposal (some planned) =
      some ⟨taskPin, .plannedInformation, 3 / 4, utilityModel⟩ ∧
    ResearchMeasurementEvidence.credit taskPin proposal (some observed) =
      some ⟨taskPin, .observedInformation, 3 / 2, independentRecord⟩ := by decide +kernel

theorem informative_quota_counts_resolved_research_outcomes :
    let credits := [
      (schedule taskPin).score task (.counterexample 1),
      (schedule rejectionPin).score rejectionTask .rejection,
      (schedule taskPin).score task (.identifiedSet 3 4),
      (schedule widePin).score wideTask .abstain,
      ResearchMeasurementEvidence.credit taskPin proposal (some planned)].filterMap id
    ResearchCredit.reachesInformativeQuota 3 credits = true ∧
      ResearchCredit.reachesInformativeQuota 4 credits = false := by decide +kernel

#print axioms original_worlds_have_equal_readings_and_distinct_targets
#print axioms counterexample_rejection_set_and_abstention_score_distinctly
#print axioms selected_distinguishing_reading_supports_point
#print axioms planned_and_observed_utility_are_exact_and_distinct
#print axioms informative_quota_counts_resolved_research_outcomes

end GeoLean.TaskResearchRewardFixture
