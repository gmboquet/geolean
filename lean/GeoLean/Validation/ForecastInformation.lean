import Mathlib.Tactic

/-! A necessary condition for deterministic separation on a fixed information
partition. A correctly measured result is not an input to the policy. -/
namespace GeoLean.Validation.ForecastInformation

theorem equal_information_forces_same_action {Info Slot : Type}
    (visible : Slot → Info) (policy : Info → Bool) {a b : Slot}
    (same : visible a = visible b) :
    policy (visible a) = policy (visible b) := congrArg policy same

theorem infeasible_timely_zero_error {Info Slot : Type} (visible : Slot → Info)
    (raises : Info → Bool) (timely bad : Slot → Prop)
    (conflict : ∀ a, timely a → ∃ b, bad b ∧ visible a = visible b)
    (neverBad : ∀ b, bad b → raises (visible b) = false) :
    ¬ ∃ a, timely a ∧ raises (visible a) = true := by
  rintro ⟨a, ha, send⟩
  obtain ⟨b, hb, same⟩ := conflict a ha
  rw [same, neverBad b hb] at send
  cases send

theorem duplicate_on_equal_information {Info Slot : Type}
    (visible : Slot → Info) (policy : Info → Bool) (sameEvent : Slot → Slot → Prop)
    {first second : Slot} (distinct : first ≠ second) (matchBoth : sameEvent first second)
    (same : visible first = visible second) (sent : policy (visible first) = true) :
    first ≠ second ∧ sameEvent first second ∧ policy (visible second) = true := by
  exact ⟨distinct, matchBoth, (congrArg policy same).symm.trans sent⟩

#print axioms infeasible_timely_zero_error
#print axioms duplicate_on_equal_information

end GeoLean.Validation.ForecastInformation
