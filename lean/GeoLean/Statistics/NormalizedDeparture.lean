import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Departure relative to a local anomaly scale

A positive reference gap makes comparisons with its multiples equivalent
to comparisons in dimensionless units.
-/

namespace GeoLean.Statistics.NormalizedDeparture

noncomputable def departure (sample reference threshold : ℝ) : ℝ :=
  (sample - reference) / (threshold - reference)

theorem multiple_lt_iff (sample reference threshold multiple : ℝ)
    (hgap : reference < threshold) :
    reference + multiple * (threshold - reference) < sample ↔
      multiple < departure sample reference threshold := by
  rw [departure, lt_div_iff₀ (sub_pos.mpr hgap)]
  constructor <;> intro h <;> linarith

theorem eq_multiple_iff (sample reference threshold multiple : ℝ)
    (hgap : reference < threshold) :
    sample = reference + multiple * (threshold - reference) ↔
      departure sample reference threshold = multiple := by
  rw [departure, div_eq_iff (sub_ne_zero.mpr hgap.ne')]
  constructor <;> intro h <;> linarith

/-- A common change of temperature units cancels from both differences. -/
theorem departure_affine_invariant (sample reference threshold gain offset : ℝ)
    (hgain : gain ≠ 0) :
    departure (gain * sample + offset) (gain * reference + offset)
      (gain * threshold + offset) = departure sample reference threshold := by
  have scale (x y : ℝ) : gain * x + offset - (gain * y + offset) = gain * (x - y) := by
    ring
  simp only [departure, scale, mul_div_mul_left _ _ hgain]

#print axioms multiple_lt_iff
#print axioms eq_multiple_iff
#print axioms departure_affine_invariant

end GeoLean.Statistics.NormalizedDeparture
