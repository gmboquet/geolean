import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Box–Cox transformation with a dimensional reference value -/

namespace GeoLean.Statistics.ReferencedBoxCox

/-- The nonzero-exponent branch. The reference is expressed in the data units. -/
noncomputable def transform (exponent reference value : ℝ) : ℝ :=
  (value ^ exponent - reference ^ exponent) / exponent

theorem transform_common_scale {gain value reference : ℝ} (hg : 0 ≤ gain)
    (hv : 0 ≤ value) (hr : 0 ≤ reference) (exponent : ℝ) :
    transform exponent (gain * reference) (gain * value) =
      gain ^ exponent * transform exponent reference value := by
  rw [transform, transform, Real.mul_rpow hg hv, Real.mul_rpow hg hr,
    ← mul_sub, mul_div_assoc]

theorem transform_zero_iff {exponent reference value : ℝ} (he : 0 < exponent)
    (hr : 0 ≤ reference) (hv : 0 ≤ value) :
    transform exponent reference value = 0 ↔ value = reference := by
  rw [transform, div_eq_zero_iff, or_iff_left he.ne', sub_eq_zero]
  exact Real.rpow_left_inj hv hr he.ne'

end GeoLean.Statistics.ReferencedBoxCox
