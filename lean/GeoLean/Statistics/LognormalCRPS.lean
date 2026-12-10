import GeoLean.Statistics.GaussianOrderingProbability
import GeoLean.Statistics.LognormalLaw
import GeoLean.Statistics.ScalarCRPSTruncatedMoments

/-!
# Lognormal CRPS

Under exponential tilting the log-location is shifted by the log-variance.
This calculates both the lower observation moment and the integral of the
lognormal CDF against the first-moment weight. The latter reduces to the
ordering probability of two independent Gaussian draws.
-/

namespace GeoLean.Statistics.LognormalCRPS

open MeasureTheory
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open LognormalLaw (law)
open scoped NNReal

noncomputable section

theorem cdf_weighted_first_moment (m : ℝ) (v : ℝ≥0) :
    (∫ x, x * cdf (law m v) x ∂law m v) =
      Real.exp (m + (v : ℝ) / 2) * cdf (gaussianReal (-(v : ℝ)) (v + v)) 0 := by
  have hmeas : Measurable (cdf (law m v)) := by
    have h : (cdf (law m v)) = (ProbabilityTheory.cdf (law m v) : ℝ → ℝ) :=
      funext fun x => (ProbabilityTheory.cdf_eq_real (law m v) x).symm
    rw [h]
    exact (ProbabilityTheory.monotone_cdf (law m v)).measurable
  change (∫ x, x * cdf (law m v) x ∂(gaussianReal m v).map Real.exp) = _
  rw [integral_map (f := fun x : ℝ => x * cdf (law m v) x)
    Real.measurable_exp.aemeasurable (measurable_id.mul hmeas).aestronglyMeasurable]
  simp_rw [LognormalLaw.cdf_exp]
  calc
    _ = ∫ x, Real.exp (1 * x) * cdf (gaussianReal m v) x ∂gaussianReal m v := by simp
    _ = _ := ?_
  rw [GaussianExponentialTilt.integral_exp_mul,
    GaussianOrderingProbability.cdf_integral_eq_difference_cdf]
  simp only [one_mul, one_pow, mul_one]
  rw [show m - (m + (v : ℝ)) = -(v : ℝ) by ring]

theorem score_of_pos (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {y : ℝ} (hy : 0 < y) :
    score (law m v) y =
      y * (2 * cdf (gaussianReal m v) (Real.log y) - 1) -
      2 * Real.exp (m + (v : ℝ) / 2) *
        (cdf (gaussianReal (m + (v : ℝ)) v) (Real.log y) +
          cdf (gaussianReal (-(v : ℝ)) (v + v)) 0 - 1) := by
  letI := LognormalLaw.law_noAtoms m v hv
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf _ (LognormalLaw.integrable_id m v),
    LognormalLaw.cdf_of_pos m v hy, LognormalLaw.first_moment, LognormalLaw.lower_first_moment_of_pos m v hy,
    cdf_weighted_first_moment]
  ring

theorem score_of_nonpos (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {y : ℝ} (hy : y ≤ 0) :
    score (law m v) y =
      2 * Real.exp (m + (v : ℝ) / 2) * (1 - cdf (gaussianReal (-(v : ℝ)) (v + v)) 0) - y := by
  letI := LognormalLaw.law_noAtoms m v hv
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf _ (LognormalLaw.integrable_id m v),
    LognormalLaw.cdf_of_nonpos m v hy, LognormalLaw.first_moment,
    LognormalLaw.lower_first_moment_of_nonpos m v hy, cdf_weighted_first_moment]
  ring

theorem score_lipschitz (m : ℝ) (v : ℝ≥0) : LipschitzWith 1 (score (law m v)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
    ScalarCRPSTruncatedMoments.score_abs_difference_le _ (LognormalLaw.integrable_id m v) x y

end

end GeoLean.Statistics.LognormalCRPS
