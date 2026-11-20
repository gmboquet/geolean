import GeoLean.FEM.DirichletBump
namespace GeoLean.DirichletExamples
open GeoLean.FEM.DirichletGraph GeoLean.FEM.Variational MeasureTheory Set
open scoped InnerProductSpace
noncomputable section

theorem nonzero_source_2d : bumpSource 1 ≠ 0 := bump_source_nonzero 1
theorem nonzero_source_3d : bumpSource 2 ≠ 0 := bump_source_nonzero 2
theorem unknown_solution_2d :
    values (boxDomain 1) ((problem (boxDomain 1) 1 (bumpSource 1)).value (bumpStable 1).defined) ≠ 0 :=
  bump_solution_nonzero 1
theorem unknown_solution_3d :
    values (boxDomain 2) ((problem (boxDomain 2) 1 (bumpSource 2)).value (bumpStable 2).defined) ≠ 0 :=
  bump_solution_nonzero 2

def materialTwo : Stable (problem (boxDomain 1) 2 (bumpSource 1)) :=
  stable _ _ _ (by norm_num) (by norm_num : (-3 : ℝ) ≤ 3) (box_slab 1)
theorem derived_coercivity : materialTwo.alpha = (2/37 : ℝ) := by
  norm_num [materialTwo,stable]

def widerSlab : Stable (problem (boxDomain 1) 1 (bumpSource 1)) :=
  stable _ _ _ (by norm_num) (by norm_num : (-4 : ℝ) ≤ 4) (by
    intro x inside
    have bound := box_slab 1 x inside
    constructor <;> linarith [bound.1,bound.2])
theorem enclosure_changes_no_target :
    (problem (boxDomain 1) 1 (bumpSource 1)).value (bumpStable 1).defined =
    (problem (boxDomain 1) 1 (bumpSource 1)).value widerSlab.defined :=
  target_independent _ _ _ _ _

theorem source_integral_3d (v : Space 2 (boxDomain 2)) :
    (problem (boxDomain 2) 1 (bumpSource 2)).load v =
      ∫ x,bumpSource 2 x*(values (boxDomain 2) v : Values 2) x ∂measure 2 :=
  load_integral _ _ _ _

theorem actual_energy_error_2d (flux : Gradients 1) (candidate : Space 1 (boxDomain 1)) :
    ‖(weightedGradient (boxDomain 1) 1 (bumpSource 1) (by norm_num)).map
      ((problem (boxDomain 1) 1 (bumpSource 1)).value (bumpStable 1).defined-candidate)‖ ≤
    ‖flux-(weightedGradient (boxDomain 1) 1 (bumpSource 1) (by norm_num)).map candidate‖+
      ‖(weightedGradient (boxDomain 1) 1 (bumpSource 1) (by norm_num)).defect flux‖/
        Real.sqrt (bumpStable 1).alpha :=
  Gradient.energy_error _ (bumpStable 1) (bumpStable 1).defined flux candidate

theorem dense_equilibrium_3d (flux : Gradients 2)
    (agreement : ∀ v : raw 2 (boxDomain 2),
      ⟪flux,(weightedGradient (boxDomain 2) 1 (bumpSource 2) (by norm_num)).map
        (embedRaw (boxDomain 2) v)⟫_ℝ =
      (problem (boxDomain 2) 1 (bumpSource 2)).load (embedRaw (boxDomain 2) v)) :
    (weightedGradient (boxDomain 2) 1 (bumpSource 2) (by norm_num)).fluxLoad flux =
      (problem (boxDomain 2) 1 (bumpSource 2)).load :=
  Gradient.equilibrium_from_dense _ flux _ (embedRaw_dense _) agreement

theorem zero_load_target (d : Nat) :
    (problem (boxDomain d) 1 0).value
      (defined _ _ _ (by norm_num) (by norm_num : (-3 : ℝ) ≤ 3) (box_slab d)) = 0 := by
  symm
  apply Problem.value_unique
  intro v
  rw [form_apply]
  change 1*⟪gradients (boxDomain d) 0,gradients (boxDomain d) v⟫_ℝ =
    ⟪(0 : Values d),values (boxDomain d) v⟫_ℝ
  rw [(gradients (boxDomain d)).map_zero,inner_zero_left,inner_zero_left,mul_zero]

theorem boundary_condition_is_necessary :
    ¬ (∫ t : ℝ in (0 : ℝ)..1,(1 : ℝ)^2) ≤
      (1 : ℝ)^2*(∫ t : ℝ in (0 : ℝ)..1,(0 : ℝ)^2) := by norm_num

theorem interval_width_is_necessary :
    ¬ (∫ t : ℝ in (0 : ℝ)..4,t^2) ≤ (∫ t : ℝ in (0 : ℝ)..4,(1 : ℝ)^2) := by
  have computed : (∫ t : ℝ in (0 : ℝ)..4,t^2) = (64/3 : ℝ) := by
    have derivative : ∀ t : ℝ,HasDerivAt (fun x : ℝ => x^3/3) (t^2) t := by
      intro t
      convert ((hasDerivAt_id t).pow 3).div_const 3 using 1 <;> simp only [id_eq] <;> ring
    have result := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => derivative t) ((continuous_pow 2).intervalIntegrable 0 4)
    norm_num at result
    exact result
  rw [computed]
  norm_num

#print axioms nonzero_source_2d
#print axioms nonzero_source_3d
#print axioms unknown_solution_2d
#print axioms unknown_solution_3d
#print axioms derived_coercivity
#print axioms enclosure_changes_no_target
#print axioms source_integral_3d
#print axioms actual_energy_error_2d
#print axioms dense_equilibrium_3d
#print axioms zero_load_target
#print axioms boundary_condition_is_necessary
#print axioms interval_width_is_necessary
end
end GeoLean.DirichletExamples
