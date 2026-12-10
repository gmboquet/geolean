import GeoLean.Statistics.Taillardat2016PointMassLogisticLaw
import GeoLean.Statistics.LogisticCRPS

/-!
# Taillardat et al. (2016), Appendix B(j): exact point-mass logistic CRPS

For a nonnegative observation `y`, zero-censoring removes the negative
threshold interval from the ordinary logistic CRPS.  The removed term is the
lower squared-CDF integral at zero.  Evaluating that integral gives exactly
`1 / b * (2 * log (1 + exp (a + b*y)) - log (1 + exp a) -
1 / (1 + exp a) - (a + b*y))`.

The observation hypothesis `0 ≤ y` is essential to this printed regime.  The
law itself remains nonnegative with its atom at zero.  If `X` and `y` have unit
`u`, then `b` has unit `u⁻¹` and the score has unit `u`; all logarithm and
exponential arguments are dimensionless.
-/

namespace GeoLean.Statistics.Taillardat2016PointMassLogisticCRPS

open MeasureTheory Set Filter
open ContinuousRankedProbabilityScore (cdf score threshold)
open Taillardat2016PointMassLogisticLaw
open scoped Topology

noncomputable section

/-- The logarithmic expression printed in Appendix B(j). -/
def reference (a b y : ℝ) : ℝ :=
  (1 / b) * (2 * Real.log (1 + Real.exp (a + b * y)) - Real.log (1 + Real.exp a) -
    1 / (1 + Real.exp a) - (a + b * y))

private theorem base_loss_integrable (a b y : ℝ) (hb : 0 < b) :
    Integrable (fun x => (cdf (baseLaw a b) x - threshold y x) ^ 2) := by
  let μ := location a b
  let s := scale a b
  have hs : 0 < s := scale_pos a b hb
  have hloss : (fun x => (cdf (baseLaw a b) x - threshold y x) ^ 2) =
      (Iio y).indicator (fun x => LogisticLaw.cdfFunction μ s x ^ 2) +
        (Ici y).indicator (fun x => (1 - LogisticLaw.cdfFunction μ s x) ^ 2) := by
    funext x
    by_cases hx : y ≤ x
    · simp [hx, threshold, baseLaw, μ, s,
        LogisticLaw.cdf_eq (location a b) (scale a b) hs] ; ring
    · have hx' : x < y := lt_of_not_ge hx
      simp [hx, hx', threshold, baseLaw, μ, s,
        LogisticLaw.cdf_eq (location a b) (scale a b) hs]
  rw [hloss]
  exact Integrable.add
    ((integrable_indicator_iff measurableSet_Iio).mpr
      ((LogisticCRPS.cdf_sq_integrableOn_Iic μ s hs y).mono_set Iio_subset_Iic_self))
    ((integrable_indicator_iff measurableSet_Ici).mpr
      (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
        (LogisticCRPS.survival_sq_integrableOn_Ioi μ s hs y)))

/-- The negative-threshold contribution removed by censoring at zero. -/
theorem lower_censored_tail (a b : ℝ) (hb : 0 < b) :
    (∫ x in Iio 0, cdf (baseLaw a b) x ^ 2) =
      scale a b * (LogisticLaw.softplus a - Real.sigmoid a) := by
  rw [← integral_Iic_eq_integral_Iio]
  simp_rw [baseLaw, LogisticLaw.cdf_eq (location a b) (scale a b) (scale_pos a b hb)]
  rw [LogisticCRPS.lower_cdf_sq_integral (location a b) (scale a b) (scale_pos a b hb) 0,
    standardized_eq a b 0 hb]
  simp [LogisticLaw.cdfFunction, standardized_eq a b 0 hb]

/-- The score in softplus form, with the atom-preserving censoring correction. -/
theorem score_eq_censored_softplus (a b y : ℝ) (hb : 0 < b) (hy : 0 ≤ y) :
    score (law a b) y =
      scale a b * (LogisticLaw.softplus (a + b * y) +
        LogisticLaw.softplus (-(a + b * y)) - 1 -
          LogisticLaw.softplus a + Real.sigmoid a) := by
  letI := baseLaw_probability a b hb
  have hbase : score (baseLaw a b) y =
      scale a b * (LogisticLaw.softplus (a + b * y) +
        LogisticLaw.softplus (-(a + b * y)) - 1) := by
    rw [baseLaw, LogisticCRPS.score_eq_softplus (location a b) (scale a b)
      (scale_pos a b hb) y, standardized_eq a b y hb]
  rw [law, LeftCensoredRealLaw.score_of_nonnegative_observation (baseLaw a b) 0 y hy
    (by simpa using base_loss_integrable a b y hb)]
  simp only [sub_zero, neg_zero]
  rw [hbase, lower_censored_tail a b hb]
  ring

/-- Exact Appendix B(j) formula for its nonnegative observation regime. -/
theorem appendix_bj (a b y : ℝ) (hb : 0 < b) (hy : 0 ≤ y) :
    score (law a b) y = reference a b y := by
  have hsig : Real.sigmoid a = 1 - 1 / (1 + Real.exp a) := by
    calc
      Real.sigmoid a = 1 - Real.sigmoid (-a) := by rw [Real.sigmoid_neg]; ring
      _ = 1 - 1 / (1 + Real.exp a) := by simp [Real.sigmoid_def, one_div]
  rw [score_eq_censored_softplus a b y hb hy, LogisticLaw.softplus_neg]
  simp only [reference, scale, LogisticLaw.softplus]
  rw [hsig]
  ring

end

end GeoLean.Statistics.Taillardat2016PointMassLogisticCRPS
