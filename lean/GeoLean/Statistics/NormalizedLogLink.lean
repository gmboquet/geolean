import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# A normalized logarithmic regression link

The input and curvature are dimensionless. Positive curvature gives
a strictly increasing link on nonnegative inputs. Its zero-curvature
limit is the ordinary linear link.
-/

namespace GeoLean.Statistics.NormalizedLogLink

open Filter Set
open scoped Topology

noncomputable section

def link (a z : ℝ) : ℝ :=
  Real.log (1 + (Real.exp a - 1) * z) / a

theorem link_zero_input (a : ℝ) : link a 0 = 0 := by
  simp [link]

theorem link_one_input (a : ℝ) (ha : a ≠ 0) : link a 1 = 1 := by
  rw [link, mul_one, show 1 + (Real.exp a - 1) = Real.exp a by ring,
    Real.log_exp, div_self ha]

theorem strictMonoOn_link (a : ℝ) (ha : 0 < a) : StrictMonoOn (link a) (Ici 0) := by
  intro x hx y _ hxy
  have hd : 0 < Real.exp a - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr ha)
  have hp : 0 < 1 + (Real.exp a - 1) * x :=
    add_pos_of_pos_of_nonneg one_pos (mul_nonneg hd.le hx)
  exact div_lt_div_of_pos_right
    (Real.log_lt_log hp (add_lt_add_left (mul_lt_mul_of_pos_left hxy hd) 1)) ha

theorem link_pos (a z : ℝ) (ha : 0 < a) (hz : 0 < z) : 0 < link a z := by
  rw [← link_zero_input a]
  exact strictMonoOn_link a ha (left_mem_Ici : (0 : ℝ) ∈ Ici 0) (show z ∈ Ici 0 from hz.le) hz

theorem tendsto_link_zero (z : ℝ) : Tendsto (fun a => link a z) (𝓝[≠] 0) (𝓝 z) := by
  have hd := ((((Real.hasDerivAt_exp (0 : ℝ)).sub_const 1).mul_const z).const_add 1)
  have hlog : HasDerivAt (fun a : ℝ => Real.log (1 + (Real.exp a - 1) * z)) z 0 := by
    simpa using hd.log (by simp)
  simpa [link, smul_eq_mul, div_eq_mul_inv, mul_comm] using hlog.tendsto_slope_zero

end

end GeoLean.Statistics.NormalizedLogLink
