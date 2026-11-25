import SolverErrorBudget

namespace SolverBudgetZeroBoundary

open GeoLean.General
open private GeoLean.SolverErrorBudgetFixture.budget GeoLean.SolverErrorBudgetFixture.difference
  from SolverErrorBudget

private noncomputable def submitted (channel : ErrorChannel) : ℝ :=
  if channel = .boundary then 0 else (GeoLean.SolverErrorBudgetFixture.budget.allowance channel).val

theorem unchanged_allowance_for_other_channels (channel : ErrorChannel) (other : channel ≠ .boundary) :
    submitted channel = (GeoLean.SolverErrorBudgetFixture.budget.allowance channel).val := by
  simp [submitted, other]

theorem changed_zero_boundary_cannot_be_certified :
    ¬ ∃ checked : CheckedSolverErrorBudget GeoLean.SolverErrorBudgetFixture.difference,
      ∀ channel, (checked.allowance channel).val = submitted channel := by
  rintro ⟨checked, agrees⟩
  have zero : (checked.allowance .boundary).val = 0 := by
    simpa [submitted] using agrees .boundary
  have impossible := SolverErrorEvidence.zeroAllowance_sound (checked.allowance .boundary) zero
  norm_num [GeoLean.SolverErrorBudgetFixture.difference] at impossible

#print axioms unchanged_allowance_for_other_channels
#print axioms changed_zero_boundary_cannot_be_certified

end SolverBudgetZeroBoundary
