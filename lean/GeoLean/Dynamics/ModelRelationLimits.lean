import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic

/-! Exact finite observation and limiting relations for one regulated model. -/
namespace GeoLean.Dynamics.ModelRelationLimits

open Filter Set

def regulated {Scalar : Type*} [Field Scalar] (regulator cutoff : Scalar) : Scalar :=
  regulator * cutoff / (1 + regulator * cutoff)

theorem regulated_cast (regulator cutoff : ℚ) :
    ((regulated regulator cutoff : ℚ) : ℝ) = regulated (regulator : ℝ) (cutoff : ℝ) := by
  simp only [regulated, Rat.cast_div, Rat.cast_mul, Rat.cast_add, Rat.cast_one]

theorem remove_regulator_at_fixed_cutoff (cutoff : ℝ) :
    Tendsto (fun regulator => regulated regulator cutoff) (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds 0) := by
  have numerator : Continuous fun regulator : ℝ => regulator * cutoff :=
    continuous_id.mul continuous_const
  have denominator : Continuous fun regulator : ℝ => 1 + regulator * cutoff :=
    continuous_const.add numerator
  have response := numerator.continuousAt.div (a := (0 : ℝ)) denominator.continuousAt (by norm_num)
  simpa [regulated] using response.tendsto.mono_left nhdsWithin_le_nhds

theorem raise_cutoff_at_fixed_regulator {regulator : ℝ} (positive : 0 < regulator) :
    Tendsto (fun cutoff => regulated regulator cutoff) atTop (nhds (1 : ℝ)) := by
  have diverges : Tendsto (fun cutoff : ℝ => 1 + regulator * cutoff) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop positive tendsto_id)
  have inverse : Tendsto (fun cutoff : ℝ => (1 + regulator * cutoff)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp diverges
  have constant : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (nhds 1) := tendsto_const_nhds
  have approaches : Tendsto (fun cutoff : ℝ => 1 - (1 + regulator * cutoff)⁻¹) atTop (nhds 1) := by
    simpa only [sub_zero] using constant.sub inverse
  apply approaches.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with cutoff domain
  have denominator : (1 + regulator * cutoff) ≠ 0 := by positivity
  unfold regulated
  field_simp [denominator]
  ring

inductive LimitOrder where
  | regulatorThenCutoff
  | cutoffThenRegulator
  deriving DecidableEq

def LimitOrder.value : LimitOrder → ℚ
  | .regulatorThenCutoff => 0
  | .cutoffThenRegulator => 1

/-- Each outer limit is taken on the actual family of inner limits for that
order. A finite observation has no premise that supplies this relation. -/
def LimitOrder.Holds (order : LimitOrder) (result : ℝ) : Prop :=
  match order with
  | .regulatorThenCutoff =>
    ∃ inner : ℝ → ℝ,
      (∀ cutoff, Tendsto (fun regulator => regulated regulator cutoff)
        (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (inner cutoff))) ∧
      Tendsto inner atTop (nhds result)
  | .cutoffThenRegulator =>
    ∃ inner : ℝ → ℝ,
      (∀ regulator > 0, Tendsto (fun cutoff => regulated regulator cutoff)
        atTop (nhds (inner regulator))) ∧
      Tendsto inner (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds result)

theorem LimitOrder.exact (order : LimitOrder) (result : ℝ) :
    order.Holds result ↔ result = (order.value : ℝ) := by
  cases order with
  | regulatorThenCutoff =>
    simp only [LimitOrder.value, Rat.cast_zero]
    constructor
    · rintro ⟨inner, fixed, limit⟩
      have constant : inner = fun _ => 0 :=
        funext (fun cutoff => tendsto_nhds_unique (fixed cutoff) (remove_regulator_at_fixed_cutoff cutoff))
      rw [constant] at limit
      exact tendsto_nhds_unique limit tendsto_const_nhds
    · rintro rfl
      exact ⟨fun _ => 0, remove_regulator_at_fixed_cutoff, tendsto_const_nhds⟩
  | cutoffThenRegulator =>
    simp only [LimitOrder.value, Rat.cast_one]
    constructor
    · rintro ⟨inner, fixed, limit⟩
      have constant : inner =ᶠ[nhdsWithin (0 : ℝ) (Ioi 0)] fun _ => 1 := by
        filter_upwards [@self_mem_nhdsWithin ℝ _ 0 (Ioi 0)] with regulator positive
        exact tendsto_nhds_unique (fixed regulator positive) (raise_cutoff_at_fixed_regulator positive)
      exact tendsto_nhds_unique (limit.congr' constant) tendsto_const_nhds
    · rintro rfl
      exact ⟨fun _ => 1, fun _ positive => raise_cutoff_at_fixed_regulator positive, tendsto_const_nhds⟩

theorem iterated_limits_do_not_commute :
    ¬ ∃ result, LimitOrder.regulatorThenCutoff.Holds result ∧ LimitOrder.cutoffThenRegulator.Holds result := by
  rintro ⟨result, first, second⟩
  have zero := (LimitOrder.exact .regulatorThenCutoff result).mp first
  have one := (LimitOrder.exact .cutoffThenRegulator result).mp second
  norm_num [LimitOrder.value] at zero one
  linarith

#print axioms regulated_cast
#print axioms remove_regulator_at_fixed_cutoff
#print axioms raise_cutoff_at_fixed_regulator
#print axioms LimitOrder.exact
#print axioms iterated_limits_do_not_commute

end GeoLean.Dynamics.ModelRelationLimits
