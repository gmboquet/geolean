import GeoLean.General.AuthorityEffects

/-! The supplied original forecast milestones share one checked availability order. -/
namespace GeoLean.General

/-- The accepted roster retains the original milestone identities and input
order, with the issue and target boundary checked even for empty inputs. -/
theorem ForecastRoster.check_milestones_exact
    {issue : ClockedMilestone .forecastIssue}
    {inputs : List (ClockedMilestone .inputAvailability)}
    {target : ClockedMilestone .targetAvailability} {result : ForecastRoster}
    (accepted : ForecastRoster.check issue inputs target = some result) :
    result.issue = issue ∧ result.inputs = inputs ∧ result.target = target ∧
      issue.clock = target.clock ∧ issue.coordinate < target.coordinate ∧
      ∀ input ∈ inputs, issue.clock = input.clock ∧ input.clock = target.clock ∧
        input.coordinate ≤ issue.coordinate ∧ input.coordinate < target.coordinate := by
  obtain ⟨sameIssue, sameInputs, sameTarget, _⟩ := ForecastRoster.check_source accepted
  have present : (ForecastRoster.check issue inputs target).isSome = true := by simp [accepted]
  obtain ⟨commonClock, earlierIssue, available⟩ := ForecastRoster.check_accepts.mp present
  refine ⟨sameIssue, sameInputs, sameTarget, commonClock, earlierIssue, fun input member => ?_⟩
  obtain ⟨inputClock, _, beforeIssue, _⟩ := available input member
  exact ⟨inputClock, inputClock.symm.trans commonClock, beforeIssue, lt_of_le_of_lt beforeIssue earlierIssue⟩

#print axioms ForecastRoster.check_milestones_exact

end GeoLean.General
