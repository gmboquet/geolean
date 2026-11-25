import GeoLean.General.ImplicitPhaseTransfer

/-! The exact conservative implicit step moves a single signed amount. -/
namespace GeoLean.General.ImplicitPhaseTransferAmount

open ImplicitPhaseTransfer

theorem exact_transfer {step : Step} (admitted : step.Admissible) :
    let amount := (step.finish - step.start) * step.rate * step.exact.donor
    0 ≤ amount ∧ step.before.donor - step.exact.donor = amount ∧
      step.exact.recipient - step.before.recipient = amount := by
  have equation := step.exact_equation admitted
  have donor := equation.1
  rw [Step.denominator, add_mul, one_mul] at donor
  have conserved := equation.2
  unfold Mass.total at conserved
  exact ⟨mul_nonneg (mul_nonneg (sub_nonneg.mpr admitted.2.1.le) admitted.2.2)
    (step.exact_nonnegative admitted).1, by linarith only [donor], by linarith only [donor, conserved]⟩

#print axioms exact_transfer

end GeoLean.General.ImplicitPhaseTransferAmount
