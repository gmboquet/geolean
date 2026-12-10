import GeoLean.Statistics.LeftCensoredRealLaw
import GeoLean.Statistics.LogisticLaw

/-!
# Taillardat et al. (2016), Appendix B(j): point-mass logistic law

The uncensored logistic coordinate is `a + b * x`, with `b > 0`.  Left
censoring that real logistic law at zero gives the nonnegative law printed in
Appendix B(j).  In particular, its atom at zero is retained and equals
`Real.sigmoid a`; this is not an atomless logistic density truncated by
renormalization.

If `X` and `x` have a common unit `u`, then `a` is dimensionless, `b` has unit
`u⁻¹`, the absolutely continuous density and Dirac delta have unit `u⁻¹`, and
probabilities are dimensionless.
-/

namespace GeoLean.Statistics.Taillardat2016PointMassLogisticLaw

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

/-- Logistic location corresponding to the affine coordinate `a + b * x`. -/
def location (a b : ℝ) : ℝ := -a / b

/-- Logistic scale corresponding to the affine coordinate `a + b * x`. -/
def scale (_a b : ℝ) : ℝ := 1 / b

/-- The underlying real-valued, atomless logistic law before left censoring. -/
def baseLaw (a b : ℝ) : Measure ℝ := LogisticLaw.law (location a b) (scale a b)

/-- The nonnegative Appendix B(j) law, including its point mass at zero. -/
def law (a b : ℝ) : Measure ℝ := LeftCensoredRealLaw.law (baseLaw a b) 0

/-- The printed CDF extended by zero to negative thresholds. -/
def referenceCDF (a b x : ℝ) : ℝ := if 0 ≤ x then Real.sigmoid (a + b * x) else 0

theorem scale_pos (a b : ℝ) (hb : 0 < b) : 0 < scale a b := by
  exact one_div_pos.mpr hb

theorem standardized_eq (a b x : ℝ) (hb : 0 < b) :
    LogisticLaw.standardized (location a b) (scale a b) x = a + b * x := by
  simp only [LogisticLaw.standardized, location, scale]
  field_simp [hb.ne']
  ring

instance baseLaw_probability (a b : ℝ) (hb : 0 < b) :
    IsProbabilityMeasure (baseLaw a b) :=
  LogisticLaw.law_probability (location a b) (scale a b) (scale_pos a b hb)

instance law_probability (a b : ℝ) (hb : 0 < b) : IsProbabilityMeasure (law a b) := by
  letI := baseLaw_probability a b hb
  exact LeftCensoredRealLaw.law_probability (baseLaw a b) 0

theorem baseLaw_cdf (a b x : ℝ) (hb : 0 < b) :
    cdf (baseLaw a b) x = Real.sigmoid (a + b * x) := by
  rw [baseLaw, LogisticLaw.cdf_eq (location a b) (scale a b) (scale_pos a b hb) x,
    LogisticLaw.cdfFunction, standardized_eq a b x hb]

theorem cdf_of_nonneg (a b x : ℝ) (hb : 0 < b) (hx : 0 ≤ x) :
    cdf (law a b) x = Real.sigmoid (a + b * x) := by
  rw [law, LeftCensoredRealLaw.cdf_of_nonneg (baseLaw a b) 0 x hx, sub_zero,
    baseLaw_cdf a b x hb]

theorem cdf_of_neg (a b x : ℝ) (hx : x < 0) : cdf (law a b) x = 0 := by
  exact LeftCensoredRealLaw.cdf_of_neg (baseLaw a b) 0 x hx

theorem cdf_eq_referenceCDF (a b x : ℝ) (hb : 0 < b) :
    cdf (law a b) x = referenceCDF a b x := by
  by_cases hx : 0 ≤ x
  · rw [referenceCDF, if_pos hx, cdf_of_nonneg a b x hb hx]
  · have hx' : x < 0 := lt_of_not_ge hx
    rw [referenceCDF, if_neg hx, cdf_of_neg a b x hx']

/-- The censored law has exactly the printed atom `F(0) = sigmoid a`. -/
theorem mass_at_zero (a b : ℝ) (hb : 0 < b) :
    (law a b).real {0} = Real.sigmoid a := by
  rw [law, LeftCensoredRealLaw.mass_at_zero]
  simpa using baseLaw_cdf a b 0 hb

/-- The atom is strictly positive, so the law is not treated as continuous. -/
theorem mass_at_zero_pos (a b : ℝ) (hb : 0 < b) : 0 < (law a b).real {0} := by
  rw [mass_at_zero a b hb]
  exact Real.sigmoid_pos a

/-- The atom equals the CDF value at zero, as printed in the source. -/
theorem mass_at_zero_eq_cdf (a b : ℝ) (hb : 0 < b) :
    (law a b).real {0} = cdf (law a b) 0 := by
  rw [mass_at_zero a b hb, cdf_of_nonneg a b 0 hb (le_refl 0)]
  simp

end

end GeoLean.Statistics.Taillardat2016PointMassLogisticLaw
