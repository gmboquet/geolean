import GeoLean.FEM.WeakGradient
import GeoLean.FEM.DirichletBump
namespace GeoLean.WeakGradientExamples
open GeoLean.FEM.DirichletGraph GeoLean.FEM.Variational
open scoped InnerProductSpace
noncomputable section

theorem zero_weak (d : Nat) : IsWeakGradient (0 : Values d) (0 : Gradients d) := by
  intro t i
  change ⟪(0 : Values d),t.partialValue i⟫_ℝ =
    -⟪((coordinate d i).compLpL 2 (measure d)) 0,t.value⟫_ℝ
  rw [map_zero,inner_zero_left,inner_zero_left,neg_zero]

theorem ambient_complete_3d : CompleteSpace (H1 2) := inferInstance

theorem actual_weak_gradient_2d (u : Space 1 (boxDomain 1)) :
    IsWeakGradient (values (boxDomain 1) u) (gradients (boxDomain 1) u) :=
  isWeakGradient _ _

theorem unique_gradient_3d (u : Values 2) (g h : Gradients 2)
    (first : IsWeakGradient u g) (second : IsWeakGradient u h) : g=h := first.unique second

theorem fields_determine_states_2d (u v : Space 1 (boxDomain 1))
    (same : values (boxDomain 1) u=values (boxDomain 1) v) : u=v :=
  values_injective _ same

theorem h1_isometry_3d (u : Space 2 (boxDomain 2)) :
    ‖intoH1 (boxDomain 2) u‖=‖u‖ := (intoH1 _).norm_map u

theorem h1_preserves_unknown_solution_3d :
    H1.values 2 (intoH1 (boxDomain 2)
      ((problem (boxDomain 2) 1 (bumpSource 2)).value (bumpStable 2).defined)) ≠ 0 :=
  bump_solution_nonzero 2

theorem bump_gradient_nonzero (d : Nat) : gradients (boxDomain d) (bumpTrial d) ≠ 0 := by
  intro zero
  have bound := poincare (by norm_num : (-3 : ℝ) ≤ 3) (box_slab d) (bumpTrial d)
  rw [zero,norm_zero,mul_zero] at bound
  exact bump_source_nonzero d (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))

theorem phantom_gradient_is_impossible_2d :
    ¬ IsWeakGradient (0 : Values 1) (gradients (boxDomain 1) (bumpTrial 1)) := by
  intro weak
  exact bump_gradient_nonzero 1 (weak.unique (zero_weak 1))

theorem bump_zero_gradient_is_impossible_3d : ¬ IsWeakGradient (bumpSource 2) (0 : Gradients 2) := by
  intro weak
  exact bump_gradient_nonzero 2 ((isWeakGradient (boxDomain 2) (bumpTrial 2)).unique weak)

theorem a_zero_test_does_not_separate :
    ∃ u : Values 1,u ≠ 0 ∧ ⟪u,(0 : Values 1)⟫_ℝ=0 :=
  ⟨bumpSource 1,bump_source_nonzero 1,inner_zero_right _⟩


theorem actual_homogeneous_completion_2d :
    closure (Set.range (fun z : raw 1 (boxDomain 1) => intoH1 (boxDomain 1) (embedRaw (boxDomain 1) z))) =
      Set.range (intoH1 (boxDomain 1)) := dirichlet_h1_closure _

#print axioms actual_homogeneous_completion_2d
#print axioms zero_weak
#print axioms ambient_complete_3d
#print axioms actual_weak_gradient_2d
#print axioms unique_gradient_3d
#print axioms fields_determine_states_2d
#print axioms h1_isometry_3d
#print axioms h1_preserves_unknown_solution_3d
#print axioms bump_gradient_nonzero
#print axioms phantom_gradient_is_impossible_2d
#print axioms bump_zero_gradient_is_impossible_3d
#print axioms a_zero_test_does_not_separate
end
end GeoLean.WeakGradientExamples
