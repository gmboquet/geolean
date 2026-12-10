import GeoLean.Statistics.LogLogisticLaw
import GeoLean.Statistics.ScalarCRPSTruncatedMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
import Mathlib.Probability.Distributions.Beta

/-!
# Log-logistic CRPS and its analytic moment bridge

The scalar CRPS bridge is proved from probability-weighted moments.  The
three fields of `AnalyticBridges` are precisely the special-function
integrals not currently supplied by mathlib's ordinary hypergeometric
series API.  They are hypotheses to a conditional theorem, not axioms or
proved declarations.  The first field is the exponential-logistic first
moment, the second is its CDF-weighted first moment (a complete beta
integral), and the third is the positive truncated first moment (the
incomplete-beta/Euler-integral identity).
-/

namespace GeoLean.Statistics.LogLogisticCRPS

open MeasureTheory Set
open ProbabilityTheory (beta)
open ContinuousRankedProbabilityScore (cdf score)
open LogLogisticLaw (law)

noncomputable section

/-- The sine-normalized log-logistic first moment. -/
def meanReference (a b : ℝ) : ℝ := Real.pi * a / (b * Real.sin (Real.pi / b))

/-- The constant term printed in Taillardat et al. (2016), Appendix B(i). -/
def pairConstant (a b : ℝ) : ℝ :=
  (b - 1) / b ^ 2 * (Real.pi * a / Real.sin (Real.pi / b))

/-- The hypergeometric argument in the printed expression. -/
def hypergeometricArgument (a b y : ℝ) : ℝ := y ^ b / (a ^ b + y ^ b)

/-- The ordinary hypergeometric factor `₂F₁(1, 1; 1 + 1/b; z)`. -/
def hypergeometricFactor (a b y : ℝ) : ℝ :=
  ₂F₁ (1 : ℝ) 1 (1 + 1 / b) (hypergeometricArgument a b y)

/-- The exact printed Appendix B(i) expression for a nonnegative observation. -/
def reference (a b y : ℝ) : ℝ :=
  pairConstant a b + y * (1 - 2 * (a ^ b / (a ^ b + y ^ b)) *
    hypergeometricFactor a b y)

/-- The complete-beta value of the CDF-weighted first moment. -/
def weightedMeanReference (a b : ℝ) : ℝ := (b + 1) / (2 * b) * meanReference a b

/-- The incomplete-beta/Euler-integral value of the lower first moment. -/
def lowerMomentReference (a b y : ℝ) : ℝ :=
  y * (a ^ b / (a ^ b + y ^ b)) * (hypergeometricFactor a b y - 1)

/-- The three analytic evaluations needed to close the printed CRPS formula.
No inhabitant is asserted by this package. -/
structure AnalyticBridges (a b : ℝ) where
  first_moment : (∫ x, x ∂law a b) = meanReference a b
  cdf_weighted_first_moment :
    (∫ x, x * cdf (law a b) x ∂law a b) = weightedMeanReference a b
  lower_first_moment_of_pos : ∀ {y : ℝ}, 0 < y →
    (∫ x in Iic y, x ∂law a b) = lowerMomentReference a b y

theorem sin_pi_div_pos {b : ℝ} (hb : 1 < b) : 0 < Real.sin (Real.pi / b) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos Real.pi_pos (zero_lt_one.trans hb)
  · exact div_lt_self Real.pi_pos hb

theorem meanReference_pos {a b : ℝ} (ha : 0 < a) (hb : 1 < b) :
    0 < meanReference a b := by
  exact div_pos (mul_pos Real.pi_pos ha)
    (mul_pos (zero_lt_one.trans hb) (sin_pi_div_pos hb))

/-- A positive evaluation of the first Bochner integral also proves
integrability, since the integral of a nonintegrable function is zero. -/
theorem integrable_of_first_moment (a b : ℝ) (ha : 0 < a) (hb : 1 < b)
    (h : (∫ x, x ∂law a b) = meanReference a b) : Integrable id (law a b) := by
  by_contra hi
  have hz : (∫ x, x ∂law a b) = 0 := integral_undef hi
  rw [hz] at h
  exact (meanReference_pos ha hb).ne' h.symm

/-- Gamma reflection and recurrence identify the sine-normalized mean with
`a * B(1 + 1/b, 1 - 1/b)`. -/
theorem meanReference_eq_beta (a b : ℝ) (hb : 1 < b) :
    meanReference a b = a * beta (1 + 1 / b) (1 - 1 / b) := by
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  have hsin : Real.sin (Real.pi / b) ≠ 0 := (sin_pi_div_pos hb).ne'
  have hrec := Real.Gamma_add_one (s := 1 / b) (one_div_ne_zero hb0)
  have href := Real.Gamma_mul_Gamma_one_sub (1 / b)
  rw [meanReference, ProbabilityTheory.beta,
    show (1 + 1 / b) + (1 - 1 / b) = (2 : ℝ) by ring, Real.Gamma_two, div_one,
    show 1 + 1 / b = 1 / b + 1 by ring, hrec]
  rw [show a * (1 / b * Real.Gamma (1 / b) * Real.Gamma (1 - 1 / b)) =
      a * (1 / b) * (Real.Gamma (1 / b) * Real.Gamma (1 - 1 / b)) by ring, href]
  field_simp [hb0, hsin]

theorem pairConstant_eq_mean (a b : ℝ) (hb : 1 < b) :
    pairConstant a b = (b - 1) / b * meanReference a b := by
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  have hsin : Real.sin (Real.pi / b) ≠ 0 := (sin_pi_div_pos hb).ne'
  rw [pairConstant, meanReference]
  field_simp [hb0, hsin]

/-- Unconditional reduction of the score to its three scalar moment integrals. -/
theorem score_eq_truncated_moments (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hint : Integrable id (law a b)) :
    score (law a b) y = y * (2 * LogLogisticLaw.cdfFunction a b y - 1) +
      2 * ((∫ x, x ∂law a b) - (∫ x in Iic y, x ∂law a b) -
        ∫ x, x * cdf (law a b) x ∂law a b) := by
  letI : NoAtoms (law a b) := LogLogisticLaw.law_noAtoms a b ha (zero_lt_one.trans hb)
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf
    (law a b) hint y, LogLogisticLaw.cdf_eq a b ha (zero_lt_one.trans hb) y]

/-- Conditional on the three explicitly named analytic integrals, the scalar
CRPS bridge gives the printed positive-observation formula exactly. -/
theorem score_eq_reference_of_pos (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hy : 0 < y) (bridges : AnalyticBridges a b) :
    score (law a b) y = reference a b y := by
  letI : NoAtoms (law a b) := LogLogisticLaw.law_noAtoms a b ha (zero_lt_one.trans hb)
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf
      (law a b) (integrable_of_first_moment a b ha hb bridges.first_moment) y,
    bridges.first_moment, bridges.cdf_weighted_first_moment,
    bridges.lower_first_moment_of_pos hy,
    LogLogisticLaw.cdf_eq a b ha (zero_lt_one.trans hb) y,
    reference, pairConstant_eq_mean a b hb]
  simp only [LogLogisticLaw.cdfFunction, if_pos hy, weightedMeanReference,
    lowerMomentReference]
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  have hden : a ^ b + y ^ b ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos ha b) (Real.rpow_pos_of_pos hy b)).ne'
  field_simp [hb0, hden]
  ring

/-- For a nonpositive observation the score has an elementary affine form. -/
theorem score_of_nonpos (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hy : y ≤ 0) (bridges : AnalyticBridges a b) :
    score (law a b) y = pairConstant a b - y := by
  letI : NoAtoms (law a b) := LogLogisticLaw.law_noAtoms a b ha (zero_lt_one.trans hb)
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf
      (law a b) (integrable_of_first_moment a b ha hb bridges.first_moment) y,
    bridges.first_moment, bridges.cdf_weighted_first_moment,
    LogLogisticLaw.lower_first_moment_of_nonpos a b ha hy,
    LogLogisticLaw.cdf_of_nonpos a b ha hy, pairConstant_eq_mean a b hb,
    weightedMeanReference]
  have hb0 : b ≠ 0 := (zero_lt_one.trans hb).ne'
  field_simp [hb0]
  ring

theorem reference_zero (a b : ℝ) : reference a b 0 = pairConstant a b := by
  simp [reference]

theorem score_eq_reference_zero (a b : ℝ) (ha : 0 < a) (hb : 1 < b)
    (bridges : AnalyticBridges a b) :
    score (law a b) 0 = reference a b 0 := by
  rw [reference_zero, score_of_nonpos a b 0 ha hb le_rfl bridges, sub_zero]

/-- The source expression is used on its full nonnegative observation regime. -/
theorem score_eq_reference_of_nonneg (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hy : 0 ≤ y) (bridges : AnalyticBridges a b) :
    score (law a b) y = reference a b y := by
  rcases hy.eq_or_lt with rfl | hy
  · exact score_eq_reference_zero a b ha hb bridges
  · exact score_eq_reference_of_pos a b y ha hb hy bridges

end

end GeoLean.Statistics.LogLogisticCRPS
