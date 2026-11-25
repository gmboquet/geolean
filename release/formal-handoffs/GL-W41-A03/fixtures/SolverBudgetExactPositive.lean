import SolverErrorBudget

namespace SolverBudgetExactPositive

open GeoLean.General
open scoped BigOperators
open private GeoLean.SolverErrorBudgetFixture.budget GeoLean.SolverErrorBudgetFixture.difference
  GeoLean.SolverErrorBudgetFixture.budget_allowance GeoLean.SolverErrorBudgetFixture.sum_channels
  GeoLean.SolverErrorBudgetFixture.evidence GeoLean.SolverErrorBudgetFixture.certificate
  GeoLean.SolverErrorBudgetFixture.solution from SolverErrorBudget

private noncomputable def expected (channel : ErrorChannel) : ℝ :=
  match channel with
  | .data => 1 / 4
  | .algebraic => 1 / 2
  | .boundary => 1 / 8
  | .roundoff | .quadrature | .geometry | .reconstruction => 0

theorem exact_allowance_for_every_channel (channel : ErrorChannel) :
    (GeoLean.SolverErrorBudgetFixture.budget.allowance channel).val = expected channel := by
  rw [GeoLean.SolverErrorBudgetFixture.budget_allowance]
  cases channel <;>
    norm_num [expected, GeoLean.SolverErrorBudgetFixture.evidence, SolverErrorEvidence.allowance,
      SolverCertificate.algebraicErrorEvidence, GeoLean.SolverErrorBudgetFixture.certificate]

theorem exact_signed_decomposition :
    (∑ channel, GeoLean.SolverErrorBudgetFixture.difference channel) = (5 / 8 : ℝ) := by
  rw [GeoLean.SolverErrorBudgetFixture.sum_channels]
  norm_num [GeoLean.SolverErrorBudgetFixture.difference, GeoLean.SolverErrorBudgetFixture.certificate,
    GeoLean.SolverErrorBudgetFixture.solution]

#print axioms exact_allowance_for_every_channel
#print axioms exact_signed_decomposition

end SolverBudgetExactPositive
