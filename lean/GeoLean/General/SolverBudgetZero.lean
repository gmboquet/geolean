import GeoLean.General.SolverCertificates

/-! A complete zero solver error budget certifies the individual differences. -/
namespace GeoLean.General.SolverBudgetZero

open scoped BigOperators

theorem total_zero_iff {difference : ErrorChannel → ℝ} (budget : CheckedSolverErrorBudget difference) :
    budget.totalRadius = 0 ↔ ∀ channel, (budget.allowance channel).val = 0 := by
  unfold CheckedSolverErrorBudget.totalRadius
  have nonnegative (channel : ErrorChannel) : 0 ≤ (budget.allowance channel).val :=
    (abs_nonneg _).trans (budget.allowance channel).property
  simpa using (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (fun channel _ => nonnegative channel))

/-- Cancellation in the signed reference-to-report sum cannot replace a
proof that each actual channel vanishes. -/
theorem signed_difference_eq_zero {difference : ErrorChannel → ℝ}
    (budget : CheckedSolverErrorBudget difference) (total : budget.totalRadius = 0)
    (channel : ErrorChannel) : difference channel = 0 :=
  SolverErrorEvidence.zeroAllowance_sound (budget.allowance channel) ((total_zero_iff budget).mp total channel)

#print axioms total_zero_iff
#print axioms signed_difference_eq_zero

end GeoLean.General.SolverBudgetZero
