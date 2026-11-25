import ScientificSolverAssembly

namespace ScientificAssemblyExactPositive

open GeoLean.General.LinearSystem GeoLean.General.ScientificSolverAssembly
open GeoLean.ScientificSolverAssemblyFixture
open scoped BigOperators
open private GeoLean.ScientificSolverAssemblyFixture.qoi GeoLean.ScientificSolverAssemblyFixture.exactState
  GeoLean.ScientificSolverAssemblyFixture.reported GeoLean.ScientificSolverAssemblyFixture.reference
  GeoLean.ScientificSolverAssemblyFixture.selected GeoLean.ScientificSolverAssemblyFixture.approximation
  from ScientificSolverAssembly

private abbrev quantity := GeoLean.ScientificSolverAssemblyFixture.qoi
private noncomputable abbrev state := GeoLean.ScientificSolverAssemblyFixture.exactState
private noncomputable abbrev reported := GeoLean.ScientificSolverAssemblyFixture.reported
private noncomputable abbrev reference := GeoLean.ScientificSolverAssemblyFixture.reference
private abbrev selected := GeoLean.ScientificSolverAssemblyFixture.selected

theorem signed_original_discrepancies :
    affineValue quantity state - reported = -(1 / 11 : ℝ) ∧
      reference selected.model - reported = (7 / 44 : ℝ) := by
  have originalReport : reported = (2 : ℝ) := by
    change 2 + (∑ i : Fin 2, (quantity.weights[i.val]?.getD 0 : ℚ) *
      (selected.request.approximation.v i : ℝ)) = (2 : ℝ)
    rw [Fin.sum_univ_two]
    norm_num [quantity, selected, Approximation.v, GeoLean.ScientificSolverAssemblyFixture.qoi,
      GeoLean.ScientificSolverAssemblyFixture.selected, GeoLean.ScientificSolverAssemblyFixture.approximation]
  constructor
  · rw [exact_affine_target_value, originalReport]
    norm_num
  · change affineValue quantity state + 1 / 4 - reported = (7 / 44 : ℝ)
    rw [exact_affine_target_value, originalReport]
    norm_num

#print axioms signed_original_discrepancies

end ScientificAssemblyExactPositive
