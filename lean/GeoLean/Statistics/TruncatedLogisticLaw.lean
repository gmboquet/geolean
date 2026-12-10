import GeoLean.Statistics.LogisticLaw
import GeoLean.Statistics.UpperTailConditionalLaw

/-!
# Logistic laws conditioned to the strictly positive half-line

`Logis⁰(μ, s)` is the ordinary logistic law conditioned on `X > 0`.
The lower-tail probability at zero is `p`; the normalizing upper-tail
probability is therefore `1 - p`, not `p`.
-/

namespace GeoLean.Statistics.TruncatedLogisticLaw

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

/-- The ordinary logistic CDF evaluated at the truncation point zero. -/
def p (μ s : ℝ) : ℝ := LogisticLaw.cdfFunction μ s 0

/-- The zero-truncated logistic probability law. -/
def law (μ s : ℝ) : Measure ℝ := cond (LogisticLaw.law μ s) (Ioi 0)

private theorem sigmoid_eq_exp_div (z : ℝ) :
    Real.sigmoid z = Real.exp z / (1 + Real.exp z) := by
  rw [Real.sigmoid_def, Real.exp_neg]
  field_simp [Real.exp_ne_zero z]
  ring

/-- The source's exponential formula for `p`. -/
theorem p_eq_exp (μ s : ℝ) :
    p μ s = Real.exp (-μ / s) / (1 + Real.exp (-μ / s)) := by
  rw [p, LogisticLaw.cdfFunction]
  change Real.sigmoid ((0 - μ) / s) = _
  rw [show (0 - μ) / s = -μ / s by ring, sigmoid_eq_exp_div]

theorem p_pos (μ s : ℝ) : 0 < p μ s := by
  exact Real.sigmoid_pos _

theorem p_lt_one (μ s : ℝ) : p μ s < 1 := by
  exact LogisticLaw.cdfFunction_lt_one μ s 0

theorem one_sub_p_pos (μ s : ℝ) : 0 < 1 - p μ s := by
  exact sub_pos.mpr (p_lt_one μ s)

private theorem upperTailMass (μ s : ℝ) (hs : 0 < s) :
    (LogisticLaw.law μ s).real (Ioi 0) = 1 - p μ s := by
  letI := LogisticLaw.law_probability μ s hs
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one]
  change 1 - cdf (LogisticLaw.law μ s) 0 = 1 - p μ s
  rw [LogisticLaw.cdf_eq μ s hs 0]
  rfl

theorem measure_upperTail_ne_zero (μ s : ℝ) (hs : 0 < s) :
    LogisticLaw.law μ s (Ioi 0) ≠ 0 := by
  intro hz
  have hr := upperTailMass μ s hs
  have hr0 : (LogisticLaw.law μ s).real (Ioi 0) = 0 := by
    rw [Measure.real, hz]
    simp
  rw [hr0] at hr
  exact (one_sub_p_pos μ s).ne' (by linarith)

instance law_probability (μ s : ℝ) (hs : 0 < s) : IsProbabilityMeasure (law μ s) := by
  letI := LogisticLaw.law_probability μ s hs
  exact cond_isProbabilityMeasure (measure_upperTail_ne_zero μ s hs)

instance law_noAtoms (μ s : ℝ) : NoAtoms (law μ s) := by
  exact UpperTailConditionalLaw.noAtoms_cond_upper (LogisticLaw.law μ s) 0

theorem integrable_id (μ s : ℝ) (hs : 0 < s) : Integrable id (law μ s) := by
  letI := LogisticLaw.law_probability μ s hs
  exact UpperTailConditionalLaw.integrable_cond_upper (LogisticLaw.law μ s) 0
    (measure_upperTail_ne_zero μ s hs) (LogisticLaw.integrable_id μ s hs)

/-- Above zero, truncation subtracts `p` and divides by `1 - p`. -/
theorem cdf_of_nonneg (μ s : ℝ) (hs : 0 < s) {y : ℝ} (hy : 0 ≤ y) :
    cdf (law μ s) y = (LogisticLaw.cdfFunction μ s y - p μ s) / (1 - p μ s) := by
  letI := LogisticLaw.law_probability μ s hs
  rw [law, UpperTailConditionalLaw.cdf_cond_upper _ _ _ hy,
    LogisticLaw.cdf_eq μ s hs y, LogisticLaw.cdf_eq μ s hs 0, upperTailMass μ s hs]
  rfl

/-- The truncated law has zero CDF at and below the truncation point. -/
theorem cdf_of_nonpos (μ s : ℝ) {y : ℝ} (hy : y ≤ 0) :
    cdf (law μ s) y = 0 := by
  exact UpperTailConditionalLaw.cdf_cond_upper_of_le (LogisticLaw.law μ s) hy

theorem cdf_of_neg (μ s : ℝ) {y : ℝ} (hy : y < 0) :
    cdf (law μ s) y = 0 :=
  cdf_of_nonpos μ s hy.le

end

end GeoLean.Statistics.TruncatedLogisticLaw
