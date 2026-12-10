import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Inverting positive cubic responses

A nonnegative size inferred from a response proportional to its cube has a
unique inverse. A one-sided constraint on the response gives a one-sided
constraint on size when its coefficient is positive.
-/

namespace GeoLean.Inference.CubicResponse

noncomputable def cubeRoot (x : ℝ) : ℝ := x ^ (1 / 3 : ℝ)

theorem cube_cubeRoot {x : ℝ} (hx : 0 ≤ x) : cubeRoot x ^ (3 : ℕ) = x := by
  rw [cubeRoot, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hx]
  norm_num

theorem cubeRoot_cube {x : ℝ} (hx : 0 ≤ x) : cubeRoot (x ^ (3 : ℕ)) = x := by
  have hc : 0 ≤ cubeRoot (x ^ (3 : ℕ)) := Real.rpow_nonneg (pow_nonneg hx _) _
  have h := cube_cubeRoot (pow_nonneg hx 3)
  apply le_antisymm
  · exact (pow_le_pow_iff_left₀ hc hx (by decide : (3 : ℕ) ≠ 0)).1 h.le
  · exact (pow_le_pow_iff_left₀ hx hc (by decide : (3 : ℕ) ≠ 0)).1 h.ge

theorem atMost_iff {size coefficient bound : ℝ} (hs : 0 ≤ size) (hc : 0 < coefficient)
    (hb : 0 ≤ bound) :
    coefficient * size ^ (3 : ℕ) ≤ bound ↔ size ≤ cubeRoot (bound / coefficient) := by
  have hh : 0 ≤ cubeRoot (bound / coefficient) :=
    Real.rpow_nonneg (div_nonneg hb hc.le) _
  rw [← pow_le_pow_iff_left₀ hs hh (by decide : (3 : ℕ) ≠ 0),
    cube_cubeRoot (div_nonneg hb hc.le)]
  rw [le_div_iff₀ hc, mul_comm coefficient]

theorem atLeast_iff {size coefficient bound : ℝ} (hs : 0 ≤ size) (hc : 0 < coefficient)
    (hb : 0 ≤ bound) :
    bound ≤ coefficient * size ^ (3 : ℕ) ↔ cubeRoot (bound / coefficient) ≤ size := by
  have hh : 0 ≤ cubeRoot (bound / coefficient) :=
    Real.rpow_nonneg (div_nonneg hb hc.le) _
  rw [← pow_le_pow_iff_left₀ hh hs (by decide : (3 : ℕ) ≠ 0),
    cube_cubeRoot (div_nonneg hb hc.le)]
  rw [div_le_iff₀ hc, mul_comm coefficient]

theorem predictedSize_rescale {bound referenceCoefficient scale : ℝ} (hb : 0 ≤ bound)
    (hc : 0 < referenceCoefficient) (hs : 0 < scale) :
    cubeRoot (bound / (referenceCoefficient / scale)) =
      cubeRoot scale * cubeRoot (bound / referenceCoefficient) := by
  have rearrange :
      bound / (referenceCoefficient / scale) = scale * (bound / referenceCoefficient) := by
    field_simp
  rw [rearrange, cubeRoot, Real.mul_rpow hs.le (div_nonneg hb hc.le)]
  rfl

#print axioms cube_cubeRoot
#print axioms cubeRoot_cube
#print axioms atMost_iff
#print axioms atLeast_iff
#print axioms predictedSize_rescale

end GeoLean.Inference.CubicResponse
