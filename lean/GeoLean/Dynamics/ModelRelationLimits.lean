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

#print axioms regulated_cast
#print axioms remove_regulator_at_fixed_cutoff
#print axioms raise_cutoff_at_fixed_regulator

end GeoLean.Dynamics.ModelRelationLimits
