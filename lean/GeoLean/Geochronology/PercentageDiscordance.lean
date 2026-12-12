import Mathlib

/-!
# Signed percentage discordance for two geochronological dates

This module is limited to the scalar formula
`D = ((T76 - T86) / T76) * 100`.  The real-valued dates are point estimates;
their source units and row identities are separate metadata.  `DatesCoherent`
makes the same-unit and same-row premises explicit.  The algebraic results
additionally require a nonzero denominator, and the sign characterizations
require a positive denominator.

No isotope-ratio reduction, uncertainty propagation, regression, weighted mean,
concordia calculation, or impact simulation is represented here.
-/

namespace GeoLean.Geochronology

/-- The two date inputs carry the same source unit and come from the same row. -/
def DatesCoherent {Unit Row : Type*}
    (unit76 unit86 : Unit) (row76 row86 : Row) : Prop :=
  unit76 = unit86 ∧ row76 = row86

/-- Signed percentage discordance `(T76 - T86) / T76 * 100`.
Lean's total division is guarded by hypotheses in every algebraic theorem below. -/
noncomputable def signedPercentageDiscordance (T76 T86 : ℝ) : ℝ :=
  (T76 - T86) / T76 * 100

/-- Denominator-guarded equivalent form `D = 100 * (1 - T86 / T76)`. -/
theorem signedPercentageDiscordance_eq_alternative (T76 T86 : ℝ)
    (hT76 : T76 ≠ 0) :
    signedPercentageDiscordance T76 T86 = 100 * (1 - T86 / T76) := by
  unfold signedPercentageDiscordance
  field_simp [hT76]

/-- Clearing the nonzero denominator gives the numerator times one hundred. -/
theorem signedPercentageDiscordance_mul_denominator (T76 T86 : ℝ)
    (hT76 : T76 ≠ 0) :
    signedPercentageDiscordance T76 T86 * T76 = (T76 - T86) * 100 := by
  unfold signedPercentageDiscordance
  field_simp [hT76]

/-- Discordance vanishes exactly when the two date point estimates agree. -/
theorem signedPercentageDiscordance_eq_zero_iff (T76 T86 : ℝ)
    (hT76 : T76 ≠ 0) :
    signedPercentageDiscordance T76 T86 = 0 ↔ T86 = T76 := by
  unfold signedPercentageDiscordance
  constructor
  · intro h
    have hdiv : (T76 - T86) / T76 = 0 :=
      (mul_eq_zero.mp h).resolve_right (by norm_num)
    have hnum : T76 - T86 = 0 :=
      (div_eq_zero_iff.mp hdiv).resolve_right hT76
    linarith
  · rintro rfl
    simp

/-- For positive `T76`, discordance is positive exactly when `T86 < T76`. -/
theorem signedPercentageDiscordance_pos_iff (T76 T86 : ℝ)
    (hT76 : 0 < T76) :
    0 < signedPercentageDiscordance T76 T86 ↔ T86 < T76 := by
  unfold signedPercentageDiscordance
  rw [mul_pos_iff_of_pos_right (by norm_num : (0 : ℝ) < 100),
    div_pos_iff_of_pos_right hT76, sub_pos]

/-- For positive `T76`, discordance is negative exactly when `T76 < T86`. -/
theorem signedPercentageDiscordance_neg_iff (T76 T86 : ℝ)
    (hT76 : 0 < T76) :
    signedPercentageDiscordance T76 T86 < 0 ↔ T76 < T86 := by
  unfold signedPercentageDiscordance
  constructor
  · intro h
    have hdiv : (T76 - T86) / T76 < 0 := by
      have hmul : (T76 - T86) / T76 * 100 < 0 * 100 := by simpa using h
      exact (mul_lt_mul_iff_left₀ (by norm_num : (0 : ℝ) < 100)).mp hmul
    rcases div_neg_iff.mp hdiv with hcase | hcase
    · linarith [hcase.2, hT76]
    · linarith [hcase.1]
  · intro h
    exact mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (sub_neg.mpr h) hT76) (by norm_num)

/-- For positive `T76`, discordance is nonnegative exactly when `T86 ≤ T76`. -/
theorem signedPercentageDiscordance_nonneg_iff (T76 T86 : ℝ)
    (hT76 : 0 < T76) :
    0 ≤ signedPercentageDiscordance T76 T86 ↔ T86 ≤ T76 := by
  constructor
  · intro h
    by_contra! hlt
    exact (not_lt_of_ge h) ((signedPercentageDiscordance_neg_iff T76 T86 hT76).mpr hlt)
  · intro h
    by_contra! hlt
    have hgt : T76 < T86 :=
      (signedPercentageDiscordance_neg_iff T76 T86 hT76).mp hlt
    linarith

/-- For positive `T76`, discordance is nonpositive exactly when `T76 ≤ T86`. -/
theorem signedPercentageDiscordance_nonpos_iff (T76 T86 : ℝ)
    (hT76 : 0 < T76) :
    signedPercentageDiscordance T76 T86 ≤ 0 ↔ T76 ≤ T86 := by
  constructor
  · intro h
    by_contra! hlt
    exact (not_lt_of_ge h) ((signedPercentageDiscordance_pos_iff T76 T86 hT76).mpr hlt)
  · intro h
    by_contra! hlt
    have hgt : T86 < T76 :=
      (signedPercentageDiscordance_pos_iff T76 T86 hT76).mp hlt
    linarith

/-- Coherently rescaling both dates by one nonzero unit factor leaves the ratio
unchanged.  Thus conversion between common date units cannot change `D`. -/
theorem signedPercentageDiscordance_rescale (T76 T86 scale : ℝ)
    (hT76 : T76 ≠ 0) (hscale : scale ≠ 0) :
    signedPercentageDiscordance (scale * T76) (scale * T86) =
      signedPercentageDiscordance T76 T86 := by
  unfold signedPercentageDiscordance
  field_simp [hT76, hscale]

end GeoLean.Geochronology
