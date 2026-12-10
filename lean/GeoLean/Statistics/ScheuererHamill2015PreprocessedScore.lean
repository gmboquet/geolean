import GeoLean.Statistics.ScheuererHamill2015Preprocessing
import GeoLean.Statistics.ScheuererHamill2015Regression

/-!
# Scheuerer and Hamill (2015), score after preprocessing

For each supplied source rank and fitted upper-tail map, use the
adjusted forecast to construct the neighborhood predictors.
-/

namespace GeoLean.Statistics.ScheuererHamill2015PreprocessedScore

open MeasureTheory ProbabilityTheory Set
open ScheuererHamill2015Preprocessing (adjustedDepth upperTailCutoff adjusted_depth_nonneg)
open ScheuererHamill2015Regression (Coefficients Climatology PublishedBounds PositiveClimatology
  neighborhoodPredictors nonlinearMean nonlinearSpread fittedLaw)

variable {Cell Member : Type*}

theorem score_from_quantile_mapped_inputs [Fintype Cell] [Fintype Member] [Nonempty Member]
    (r : ℝ) (d : Cell → ℝ) (hr : 0 < r) (hclose : ∃ x, 0 ≤ d x ∧ d x < r)
    {raw level : Cell → Member → ℝ} (hlevel : ∀ x j, level x j ∈ Ioc (0 : ℝ) 1)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hsupport : ∀ t < 0, cdf G t = 0)
    (intercept slope : Cell → ℝ)
    (htail : ∀ x j, upperTailCutoff < level x j → 0 ≤ intercept x + slope x * raw x j)
    (water : Cell → Member → ℝ) (hw : ∀ x j, 0 ≤ water x j)
    (a : Coefficients) (c : Climatology) (ha : PublishedBounds a) (hc : PositiveClimatology c)
    (y : ℝ) (hy : 0 ≤ y) :
    let forecast := fun x j => adjustedDepth G (level x j) (raw x j) (intercept x) (slope x)
    let p := neighborhoodPredictors r d forecast water
    let μ := nonlinearMean a c p
    let σ := nonlinearSpread a c p μ
    ContinuousRankedProbabilityScore.score (fittedLaw a c p) y =
      ScheuererHamill2015CensoredGammaCRPS.equationTenFormula (μ ^ 2 / σ ^ 2) (σ ^ 2 / μ) c.shift y := by
  exact ScheuererHamill2015Regression.neighborhood_fitted_score r d hr hclose _ water
    (adjusted_depth_nonneg (fun x j => (hlevel x j).1) G hsupport intercept slope htail)
    hw a c ha hc y hy

end GeoLean.Statistics.ScheuererHamill2015PreprocessedScore
