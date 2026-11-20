import GeoLean.FEM.VariationalAdapter
import Mathlib.MeasureTheory.Function.L2Space
namespace GeoLean.VariationalExamples
open GeoLean.FEM.Variational
open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def model (forcing : V) : Problem V where
  form := (4 : ℝ) • innerSL ℝ
  load := innerSL ℝ forcing

def stable (forcing : V) : Stable (model forcing) where
  alpha := 4
  positive := by norm_num
  coercive := by
    intro v
    change 4*‖v‖^2 ≤ 4*⟪v,v⟫_ℝ
    rw [real_inner_self_eq_norm_sq]

def gradient (forcing : V) : Gradient (model forcing) V where
  map := (2 : ℝ) • ContinuousLinearMap.id ℝ V
  constitutive := by
    intro u v
    change 4*⟪u,v⟫_ℝ = ⟪(2 : ℝ) • u,(2 : ℝ) • v⟫_ℝ
    simp [inner_smul_left,inner_smul_right]
    ring

theorem value_formula [CompleteSpace V] (forcing : V) :
    (model forcing).value (stable forcing).defined = (1/4 : ℝ) • forcing := by
  symm
  apply Problem.value_unique
  intro v
  change 4*⟪(1/4 : ℝ) • forcing,v⟫_ℝ = ⟪forcing,v⟫_ℝ
  simp [inner_smul_left]

theorem l2_target (forcing : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ)) :
    (model forcing).value (stable forcing).defined = (1/4 : ℝ) • forcing := value_formula forcing

theorem scalar_target : (model (4 : ℝ)).value (stable (4 : ℝ)).defined=1 := by
  rw [value_formula]; norm_num

def exactFlux : Equilibrated (gradient (4 : ℝ)) where
  flux := 2
  equation := by
    apply ContinuousLinearMap.ext
    intro v
    simp [Gradient.fluxLoad,gradient,model,RCLike.inner_apply] <;> ring

theorem half_candidate_energy :
    ‖(gradient (4 : ℝ)).map ((model (4 : ℝ)).value (stable (4 : ℝ)).defined-1/2)‖ ≤ 1 := by
  have bound := exactFlux.energy_error (stable (4 : ℝ)) (stable (4 : ℝ)).defined (1/2)
  change ‖(gradient (4 : ℝ)).map (_-1/2)‖ ≤ ‖(2 : ℝ)-2*(1/2)‖ at bound
  norm_num at bound ⊢
  exact bound

theorem imperfect_flux_energy :
    ‖(gradient (4 : ℝ)).map ((model (4 : ℝ)).value (stable (4 : ℝ)).defined)‖ ≤
      ‖(gradient (4 : ℝ)).defect 0‖/2 := by
  have bound := (gradient (4 : ℝ)).energy_error (stable (4 : ℝ)) (stable (4 : ℝ)).defined 0 0
  have square : Real.sqrt (stable (4 : ℝ)).alpha=2 := by norm_num [stable]
  simpa [gradient,square] using bound

theorem witness_independent [CompleteSpace V] (forcing : V) (other : Stable (model forcing)) :
    (model forcing).value (stable forcing).defined=(model forcing).value other.defined :=
  (stable forcing).target_independent other

theorem legacy_reliability_is_derived :
    ((gradient (4 : ℝ)).reliability (stable (4 : ℝ)) (stable (4 : ℝ)).defined 2 (1/2)).estimator = 1 := by
  change ‖(2 : ℝ)-2*(1/2)‖+‖(gradient (4 : ℝ)).defect 2‖/Real.sqrt 4=1
  have zero := exactFlux.defect_zero
  change (gradient (4 : ℝ)).defect 2=0 at zero
  rw [zero,norm_zero,zero_div,add_zero]
  norm_num

def shifted : AffineLift (model (4 : ℝ)) ℝ where
  embed := ContinuousLinearMap.id ℝ ℝ
  offset := 1
  form := (model (4 : ℝ)).form
  load := (8 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  form_identity := by intro u v; rfl
  load_identity := by intro v; simp [model,RCLike.inner_apply] <;> ring

theorem affine_load_and_target :
    shifted.value (stable (4 : ℝ)).defined=2 ∧
    ∀ v,shifted.form (shifted.value (stable (4 : ℝ)).defined) (shifted.embed v)=shifted.load (shifted.embed v) := by
  constructor
  · change 1+(model (4 : ℝ)).value (stable (4 : ℝ)).defined=2
    rw [scalar_target]; norm_num
  · exact shifted.weak_equation _

theorem zero_form_not_coercive : ¬ Nonempty (Stable ({form:=0,load:=0} : Problem ℝ)) := by
  rintro ⟨s⟩
  have bound := s.coercive 1
  norm_num at bound
  linarith [s.positive]

theorem dropped_defect_is_false :
    ¬ ‖(gradient (4 : ℝ)).map ((model (4 : ℝ)).value (stable (4 : ℝ)).defined)‖ ≤ 0 := by
  rw [scalar_target]
  norm_num [gradient]

theorem wrong_state_denominator_is_false :
    ¬ ‖(model (4 : ℝ)).value (stable (4 : ℝ)).defined‖ ≤ ‖(2 : ℝ)‖/(stable (4 : ℝ)).alpha := by
  rw [scalar_target]
  norm_num [stable]

#print axioms value_formula
#print axioms l2_target
#print axioms scalar_target
#print axioms half_candidate_energy
#print axioms imperfect_flux_energy
#print axioms witness_independent
#print axioms legacy_reliability_is_derived
#print axioms affine_load_and_target
#print axioms zero_form_not_coercive
#print axioms dropped_defect_is_false
#print axioms wrong_state_denominator_is_false
end
end GeoLean.VariationalExamples
