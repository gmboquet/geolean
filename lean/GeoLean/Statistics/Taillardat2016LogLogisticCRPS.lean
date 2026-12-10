import GeoLean.Statistics.LogLogisticCRPS

/-!
# Taillardat et al. (2016), Appendix B(i)

For `X ~ Log-Logis(a, b)`, `a > 0` and `b > 1`.  If `X` and the
observation `y` have unit `u`, then `a` and the score have unit `u`, `b`
is dimensionless, and the density has unit `u⁻¹`.  The support is
`(0, ∞)`.  The printed formula is used for `0 ≤ y`; negative observations
have the separate affine form proved in `LogLogisticCRPS.score_of_nonpos`.

The source is physical PDF page 18 (printed page 2391) of the supplied
20-page publisher PDF.  Physical page 17 is printed page 2390 and does not
contain Appendix B(i).
-/

namespace GeoLean.Statistics.Taillardat2016LogLogisticCRPS

open MeasureTheory
open ContinuousRankedProbabilityScore (score)
open LogLogisticLaw (law)
open LogLogisticCRPS (AnalyticBridges)

noncomputable section

/-- Literal transcription of the printed Appendix B(i) expression. -/
def reference (a b y : ℝ) : ℝ :=
  (b - 1) / b ^ 2 * (Real.pi * a / Real.sin (Real.pi / b)) +
    y * (1 - 2 * (a ^ b / (a ^ b + y ^ b)) *
      ₂F₁ (1 : ℝ) 1 (1 + 1 / b) (y ^ b / (a ^ b + y ^ b)))

theorem reference_eq_logLogistic (a b y : ℝ) :
    reference a b y = LogLogisticCRPS.reference a b y := by
  rfl

/-- The printed formula, conditional only on the explicitly isolated
hypergeometric/incomplete-beta and first-moment evaluations. -/
theorem appendix_bi (a b y : ℝ) (ha : 0 < a) (hb : 1 < b) (hy : 0 ≤ y)
    (bridges : AnalyticBridges a b) :
    score (law a b) y = reference a b y := by
  rw [reference_eq_logLogistic]
  exact LogLogisticCRPS.score_eq_reference_of_nonneg a b y ha hb hy bridges

/-- The negative-observation extension is not printed in Appendix B(i). -/
theorem appendix_bi_nonpos (a b y : ℝ) (ha : 0 < a) (hb : 1 < b) (hy : y ≤ 0)
    (bridges : AnalyticBridges a b) :
    score (law a b) y = LogLogisticCRPS.pairConstant a b - y :=
  LogLogisticCRPS.score_of_nonpos a b y ha hb hy bridges

end

end GeoLean.Statistics.Taillardat2016LogLogisticCRPS
