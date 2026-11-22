import GeoLean.General.SolverCertificates

namespace GeoLean.SolverErrorBudgetFixture
open GeoLean.General
open scoped BigOperators

private def certificate : SolverCertificate (Fin 1) where
  operator := fun _ _ => 4
  rhs := fun _ => 6
  candidate := fun _ => 1
  stabilityLower := 4
  residualUpper := 2
  stabilityLower_positive := by norm_num
  residualUpper_nonnegative := by norm_num
  symmetric := by intros; rfl
  dominant := by
    intro coordinate
    fin_cases coordinate
    norm_num [MatrixBounds.off, Fin.sum_univ_one]
  residualUpper_witness := by
    norm_num [MatrixBounds.squareNorm, MatrixBounds.applyMatrix, Fin.sum_univ_one]
  channels := fun _ => .unresolved

private noncomputable def solution (_ : Fin 1) : ℝ := 3 / 2

private theorem solves_original :
    MatrixBounds.applyMatrix certificate.operator solution = certificate.rhs := by
  funext coordinate
  norm_num [MatrixBounds.applyMatrix, certificate, solution, Fin.sum_univ_one]

private noncomputable def difference : ErrorChannel → ℝ
  | .data => 1 / 4
  | .algebraic => solution 0 - certificate.candidate 0
  | .boundary => -(1 / 8)
  | .roundoff | .quadrature | .geometry | .reconstruction => 0

private noncomputable def evidence : ∀ channel, SolverErrorEvidence (difference channel)
  | .data => .bounded (1 / 4) (by norm_num [difference])
  | .algebraic => certificate.algebraicErrorEvidence solution solves_original 0
  | .boundary => .bounded (1 / 8) (by norm_num [difference])
  | .roundoff => .exactZero rfl
  | .quadrature => .exactZero rfl
  | .geometry => .exactZero rfl
  | .reconstruction => .exactZero rfl

private theorem allEvidencePresent (channel : ErrorChannel) :
    (evidence channel).allowance.isSome = true := by
  cases channel <;> rfl

private theorem checkedPresent : (CheckedSolverErrorBudget.check evidence).isSome = true :=
  (CheckedSolverErrorBudget.check_accepts evidence).mpr allEvidencePresent

private noncomputable def budget : CheckedSolverErrorBudget difference :=
  (CheckedSolverErrorBudget.check evidence).get checkedPresent

private theorem budget_allowance (channel : ErrorChannel) :
    (budget.allowance channel).val = ((evidence channel).allowance.get (allEvidencePresent channel)).val := by
  simp [budget, CheckedSolverErrorBudget.check, allEvidencePresent]

private theorem all_channels :
    (Finset.univ : Finset ErrorChannel) =
      {.data, .algebraic, .roundoff, .quadrature, .geometry, .boundary, .reconstruction} := by
  decide +kernel

private theorem sum_channels (term : ErrorChannel → ℝ) :
    (∑ channel, term channel) =
      term .data + (term .algebraic + (term .roundoff + (term .quadrature +
        (term .geometry + (term .boundary + term .reconstruction))))) := by
  rw [all_channels]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]

theorem exact_original_algebraic_radius :
    ((evidence .algebraic).allowance.map Subtype.val) = some (1 / 2 : ℝ) := by
  rw [show evidence .algebraic = certificate.algebraicErrorEvidence solution solves_original 0 from rfl,
    SolverCertificate.algebraicErrorEvidence_radius]
  norm_num [certificate]

theorem exact_total_radius :
    budget.totalRadius = (7 / 8 : ℝ) := by
  unfold CheckedSolverErrorBudget.totalRadius
  rw [sum_channels]
  simp only [budget_allowance]
  norm_num [evidence,
    SolverErrorEvidence.allowance, SolverCertificate.algebraicErrorEvidence, certificate]

theorem verified_total_coordinate_enclosure :
    |(13 / 8 : ℝ) - 1| ≤ 7 / 8 := by
  rw [← exact_total_radius]
  apply budget.sound
  rw [sum_channels]
  norm_num [difference, certificate, solution]

private noncomputable def unresolvedAt (missing : ErrorChannel) (channel : ErrorChannel) :
    SolverErrorEvidence (difference channel) :=
  if channel = missing then .unresolved else evidence channel

theorem every_unresolved_channel_refuses_original_total (missing : ErrorChannel) :
    (CheckedSolverErrorBudget.check (unresolvedAt missing)).isSome = false :=
  CheckedSolverErrorBudget.refuses_unresolved (unresolvedAt missing) missing (by simp [unresolvedAt])

theorem nonzero_boundary_cannot_supply_zero_allowance :
    ¬ ∃ allowance : {radius : ℝ // |difference .boundary| ≤ radius}, allowance.val = 0 := by
  rintro ⟨allowance, zero⟩
  have falseZero := SolverErrorEvidence.zeroAllowance_sound allowance zero
  norm_num [difference] at falseZero

theorem changed_reference_cannot_reuse_original_decomposition :
    (2 : ℝ) - 1 ≠ ∑ channel, difference channel := by
  rw [sum_channels]
  norm_num [difference, certificate, solution]

#print axioms exact_original_algebraic_radius
#print axioms exact_total_radius
#print axioms verified_total_coordinate_enclosure
#print axioms every_unresolved_channel_refuses_original_total
#print axioms nonzero_boundary_cannot_supply_zero_allowance
#print axioms changed_reference_cannot_reuse_original_decomposition

end GeoLean.SolverErrorBudgetFixture
