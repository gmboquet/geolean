import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Depth averaging and removal of a column mean

The averaging operator is defined by the Bochner integral over a vertical
column. A spatially constant correction changes the mean by exactly that
constant. A uniform error in a profile bounds the error in its column mean.
-/

namespace GeoLean.Continuum.DepthAverage

open MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The mean of an integrable profile on the column from bottom to surface. -/
noncomputable def mean (bottom surface : ℝ) (profile : ℝ → E) : E :=
  (surface - bottom)⁻¹ • ∫ z in bottom..surface, profile z

/-- A vertically constant correction is recovered exactly under averaging. -/
theorem mean_sub_const
    {bottom surface : ℝ} (hwet : bottom < surface)
    {profile : ℝ → E} (hprofile : IntervalIntegrable profile volume bottom surface)
    (correction : E) :
    mean bottom surface (fun z => profile z - correction) =
      mean bottom surface profile - correction := by
  unfold mean
  rw [intervalIntegral.integral_sub hprofile (intervalIntegrable_const),
    intervalIntegral.integral_const, smul_sub, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.mpr hwet.ne'), one_smul]

/-- Subtracting the column mean sets the vertical integral to zero. -/
theorem integral_sub_mean_eq_zero
    {bottom surface : ℝ} (hwet : bottom < surface)
    {profile : ℝ → E} (hprofile : IntervalIntegrable profile volume bottom surface) :
    (∫ z in bottom..surface, (profile z - mean bottom surface profile)) = 0 := by
  have hzero := mean_sub_const hwet hprofile (mean bottom surface profile)
  rw [sub_self, mean] at hzero
  exact (smul_eq_zero.mp hzero).resolve_left (inv_ne_zero (sub_ne_zero.mpr hwet.ne'))

omit [CompleteSpace E] in
/-- A pointwise error budget for two profiles is also a budget for their
depth-average discrepancy over the same positive-depth column. -/
theorem norm_mean_sub_mean_le
    {bottom surface : ℝ} (hwet : bottom < surface)
    {exactProfile approxProfile : ℝ → E}
    (hexact : IntervalIntegrable exactProfile volume bottom surface)
    (happrox : IntervalIntegrable approxProfile volume bottom surface)
    {error : ℝ} (herror : ∀ z ∈ Ioc bottom surface,
      ‖approxProfile z - exactProfile z‖ ≤ error) :
    ‖mean bottom surface approxProfile - mean bottom surface exactProfile‖ ≤ error := by
  have hdepth : 0 < surface - bottom := sub_pos.mpr hwet
  have hinv : 0 < (surface - bottom)⁻¹ := inv_pos.mpr hdepth
  have hintegral :
      ‖∫ z in bottom..surface, (approxProfile z - exactProfile z)‖ ≤
        error * (surface - bottom) := by
    simpa only [uIoc_of_le hwet.le, abs_of_pos hdepth] using
      (intervalIntegral.norm_integral_le_of_norm_le_const (a := bottom) (b := surface)
        (f := fun z => approxProfile z - exactProfile z)
        (fun z hz => herror z (by simpa only [uIoc_of_le hwet.le] using hz)))
  simp only [mean, ← smul_sub, ← intervalIntegral.integral_sub happrox hexact,
    norm_smul, Real.norm_eq_abs, abs_of_pos hinv]
  calc
    (surface - bottom)⁻¹ * ‖∫ z in bottom..surface, (approxProfile z - exactProfile z)‖ ≤
        (surface - bottom)⁻¹ * (error * (surface - bottom)) :=
      mul_le_mul_of_nonneg_left hintegral hinv.le
    _ = error := by field_simp

#print axioms mean_sub_const
#print axioms integral_sub_mean_eq_zero
#print axioms norm_mean_sub_mean_le

end GeoLean.Continuum.DepthAverage
