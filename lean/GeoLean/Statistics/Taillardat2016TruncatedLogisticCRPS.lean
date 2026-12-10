import GeoLean.Statistics.TruncatedLogisticCRPS

/-!
# Taillardat et al. (2016), Appendix B(h)

Physical PDF page 18 (printed page 2391) defines `X ~ Logis⁰(μ,s)`,
`ω = (y-μ)/s`, and `p = exp(-μ/s)/(1+exp(-μ/s))`. Its displayed formula
is preserved verbatim in `printedReference`. That formula is false for
the zero-truncated logistic law: at `μ = -log 2`, `s = 1`, and `y = 0`
it is negative. The actual conditional-law score is the separately
proved `correctedReference`, whose normalizer is `1-p`.
-/

namespace GeoLean.Statistics.Taillardat2016TruncatedLogisticCRPS

open ContinuousRankedProbabilityScore (score)
open LogisticLaw (standardized)
open TruncatedLogisticLaw (law p)

noncomputable section

/-- The standardized observation printed in Appendix B(h). -/
def omega (μ s y : ℝ) : ℝ := (y - μ) / s

/-- The literal displayed Appendix B(h) expression on printed page 2391. -/
def printedReference (μ s y : ℝ) : ℝ :=
  y - ((2 * p μ s - 1) / p μ s) *
      ((μ + s * Real.log (1 + Real.exp (-μ / s))) / p μ s) +
    s / p μ s * (2 * Real.log (1 + Real.exp (-omega μ s y)) - 1)

/-- The corrected conditional-law expression, with `1-p` as normalizer. -/
def correctedReference (μ s y : ℝ) : ℝ :=
  y + (2 * p μ s - 1) * (μ + s * Real.log (1 + Real.exp (-μ / s))) / (1 - p μ s) ^ 2 +
    s / (1 - p μ s) * (2 * Real.log (1 + Real.exp (-omega μ s y)) - 1)

/-- The exact CRPS formula for the source's zero-truncated logistic law. -/
theorem appendix_bh_corrected (μ s y : ℝ) (hs : 0 < s) (hy : 0 ≤ y) :
    score (law μ s) y = correctedReference μ s y := by
  rw [correctedReference, TruncatedLogisticCRPS.score_eq_correctedReference μ s hs hy]
  simp [TruncatedLogisticCRPS.correctedReference, LogisticLaw.softplus, standardized, omega]

/-- At these admissible parameters the literal printed expression is negative. -/
theorem printedReference_counterexample_neg :
    printedReference (-Real.log 2) 1 0 < 0 := by
  have h2 : (0 : ℝ) < 2 := by norm_num
  have hp : p (-Real.log 2) 1 = 2 / 3 := by
    rw [TruncatedLogisticLaw.p_eq_exp]
    simp only [div_one, neg_neg, Real.exp_log h2]
    norm_num
  simp only [printedReference, div_one, neg_neg, hp, omega,
    Real.exp_log h2, Real.exp_neg]
  norm_num
  rw [show -Real.log 2 + Real.log 3 = Real.log (3 / 2) by
    rw [Real.log_div (by norm_num) (by norm_num)]
    ring]
  rw [Real.exp_log h2]
  norm_num
  have hlog : Real.log (3 / 2 : ℝ) < 2 / 3 := by
    exact (Real.log_lt_sub_one_of_pos (by norm_num) (by norm_num)).trans_le (by norm_num)
  nlinarith

/-- The displayed B(h) expression cannot be the CRPS at the counterexample. -/
theorem printedReference_ne_score_at_counterexample :
    score (law (-Real.log 2) 1) 0 ≠ printedReference (-Real.log 2) 1 0 := by
  intro heq
  have hn := TruncatedLogisticCRPS.score_nonneg (-Real.log 2) 1 0
  rw [heq] at hn
  exact (not_le_of_gt printedReference_counterexample_neg) hn

/-- Consequently the literal printed B(h) formula has no valid universal proof. -/
theorem appendix_bh_printed_formula_false :
    ¬ (∀ (μ s y : ℝ), 0 < s → 0 ≤ y → score (law μ s) y = printedReference μ s y) := by
  intro h
  exact printedReference_ne_score_at_counterexample
    (h (-Real.log 2) 1 0 (by norm_num) (le_refl 0))

end

end GeoLean.Statistics.Taillardat2016TruncatedLogisticCRPS
