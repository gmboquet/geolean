import GeoLean.Statistics.ScheuererHamill2015Neighborhood
import GeoLean.Statistics.ScheuererHamill2015CensoredGammaCRPS
import GeoLean.Statistics.NormalizedLogLink

/-!
# Scheuerer and Hamill (2015), precipitation regression

The fitted mean and spread are the parameters of the latent gamma
law. Censoring keeps the climatological signed shift. The denominator
conditions concern the supplied local climatology. The coefficient
bounds are from p. 4588.
-/

namespace GeoLean.Statistics.ScheuererHamill2015Regression

open ContinuousRankedProbabilityScore (score)
open Set Filter MeasureTheory
open scoped Topology

noncomputable section

structure Climatology where
  mean : ℝ
  spread : ℝ
  meanForecast : ℝ
  meanWater : ℝ
  shift : ℝ

structure Predictors where
  occurrence : ℝ
  meanForecast : ℝ
  meanWater : ℝ
  meanDifference : ℝ

structure Coefficients where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  a4 : ℝ
  a5 : ℝ
  a6 : ℝ
  a7 : ℝ
  a8 : ℝ

structure PositiveClimatology (c : Climatology) : Prop where
  mean : 0 < c.mean
  spread : 0 < c.spread
  meanForecast : 0 < c.meanForecast
  meanWater : 0 < c.meanWater

structure ValidPredictors (p : Predictors) : Prop where
  occurrence : p.occurrence ∈ Icc (0 : ℝ) 1
  meanForecast : 0 ≤ p.meanForecast
  meanWater : 0 ≤ p.meanWater
  meanDifference : 0 ≤ p.meanDifference

structure PublishedBounds (a : Coefficients) : Prop where
  a1 : a.a1 ∈ Icc (1 / 1000 : ℝ) 1
  a2 : a.a2 ∈ Icc (1 / 1000 : ℝ) 1
  a3 : a.a3 ∈ Icc (0 : ℝ) (3 / 2)
  a4 : a.a4 ∈ Icc (0 : ℝ) (3 / 2)
  a5 : a.a5 ∈ Icc (0 : ℝ) (3 / 2)
  a6 : a.a6 ∈ Icc (1 / 10 : ℝ) 1
  a7 : a.a7 ∈ Icc (1 / 10 : ℝ) 1
  a8 : a.a8 ∈ Icc (0 : ℝ) (3 / 2)

variable {Cell Member : Type*} [Fintype Cell] [Fintype Member]

def neighborhoodPredictors (r : ℝ) (d : Cell → ℝ)
    (forecast water : Cell → Member → ℝ) : Predictors where
  occurrence := ScheuererHamill2015Neighborhood.occurrence r d forecast
  meanForecast := ScheuererHamill2015Neighborhood.neighborhoodMean r d forecast
  meanWater := ScheuererHamill2015Neighborhood.neighborhoodMean r d water
  meanDifference := ScheuererHamill2015Neighborhood.meanDifference r d forecast

theorem neighborhoodPredictors_valid [Nonempty Member] (r : ℝ) (d : Cell → ℝ)
    (hr : 0 < r) (hclose : ∃ x, 0 ≤ d x ∧ d x < r)
    (forecast water : Cell → Member → ℝ)
    (hf : ∀ x j, 0 ≤ forecast x j) (hw : ∀ x j, 0 ≤ water x j) :
    ValidPredictors (neighborhoodPredictors r d forecast water) :=
  ⟨ScheuererHamill2015Neighborhood.occurrence_mem_unitInterval r d hr hclose forecast,
   ScheuererHamill2015Neighborhood.neighborhoodMean_nonneg r d forecast hf,
   ScheuererHamill2015Neighborhood.neighborhoodMean_nonneg r d water hw,
   ScheuererHamill2015Neighborhood.meanDifference_nonneg r d forecast⟩

/-- Equation (11). -/
def baselineMean (a : Coefficients) (c : Climatology) (p : Predictors) : ℝ :=
  c.mean * (a.a2 + a.a4 * (p.meanForecast / c.meanForecast))

/-- Equation (12), written with the supplied mean. -/
def baselineSpread (a : Coefficients) (c : Climatology) (mean : ℝ) : ℝ :=
  a.a6 * c.spread * Real.sqrt (mean / c.mean)

def linearPredictor (a : Coefficients) (c : Climatology) (p : Predictors) : ℝ :=
  a.a2 + a.a3 * p.occurrence + a.a4 * (p.meanForecast / c.meanForecast) +
    a.a5 * (p.meanWater / c.meanWater)

/-- Equation (13). -/
def linearMean (a : Coefficients) (c : Climatology) (p : Predictors) : ℝ :=
  c.mean * linearPredictor a c p

/-- Equation (14). -/
def nonlinearMean (a : Coefficients) (c : Climatology) (p : Predictors) : ℝ :=
  c.mean * NormalizedLogLink.link a.a1 (linearPredictor a c p)

/-- Equation (15), written with the supplied mean. -/
def nonlinearSpread (a : Coefficients) (c : Climatology) (p : Predictors) (mean : ℝ) : ℝ :=
  a.a6 * c.spread * (mean / c.mean) ^ a.a7 + a.a8 * p.meanDifference

theorem linearMean_eq_baselineMean (a : Coefficients) (c : Climatology) (p : Predictors)
    (h3 : a.a3 = 0) (h5 : a.a5 = 0) : linearMean a c p = baselineMean a c p := by
  simp [linearMean, linearPredictor, baselineMean, h3, h5]

theorem nonlinearSpread_eq_baselineSpread (a : Coefficients) (c : Climatology) (p : Predictors)
    (mean : ℝ) (h7 : a.a7 = 1 / 2) (h8 : a.a8 = 0) :
    nonlinearSpread a c p mean = baselineSpread a c mean := by
  simp [nonlinearSpread, baselineSpread, h7, h8, Real.sqrt_eq_rpow]

theorem nonlinearMean_tendsto_linearMean (a : Coefficients) (c : Climatology) (p : Predictors) :
    Tendsto (fun t => nonlinearMean { a with a1 := t } c p) (𝓝[≠] 0) (𝓝 (linearMean a c p)) := by
  exact (NormalizedLogLink.tendsto_link_zero (linearPredictor a c p)).const_mul c.mean

theorem recovers_climatology (a : Coefficients) (c : Climatology) (p : Predictors)
    (ha : a.a1 ≠ 0) (hc : c.mean ≠ 0)
    (h2 : a.a2 = 1) (h3 : a.a3 = 0) (h4 : a.a4 = 0) (h5 : a.a5 = 0)
    (h6 : a.a6 = 1) (h8 : a.a8 = 0) :
    nonlinearMean a c p = c.mean ∧ nonlinearSpread a c p (nonlinearMean a c p) = c.spread := by
  have hm : nonlinearMean a c p = c.mean := by
    simp [nonlinearMean, linearPredictor, h2, h3, h4, h5, NormalizedLogLink.link_one_input _ ha]
  exact ⟨hm, by simp [nonlinearSpread, hm, h6, h8, hc]⟩

theorem linearPredictor_pos (a : Coefficients) (c : Climatology) (p : Predictors)
    (ha : PublishedBounds a) (hc : PositiveClimatology c) (hp : ValidPredictors p) :
    0 < linearPredictor a c p := by
  have h2 : 0 < a.a2 := (by norm_num : (0 : ℝ) < 1 / 1000).trans_le ha.a2.1
  have h3 := mul_nonneg ha.a3.1 hp.occurrence.1
  have h4 := mul_nonneg ha.a4.1 (div_nonneg hp.meanForecast hc.meanForecast.le)
  have h5 := mul_nonneg ha.a5.1 (div_nonneg hp.meanWater hc.meanWater.le)
  unfold linearPredictor
  linarith only [h2, h3, h4, h5]

theorem positive_mean_spread (a : Coefficients) (c : Climatology) (p : Predictors)
    (ha : PublishedBounds a) (hc : PositiveClimatology c) (hp : ValidPredictors p) :
    0 < nonlinearMean a c p ∧ 0 < nonlinearSpread a c p (nonlinearMean a c p) := by
  have h1 : 0 < a.a1 := (by norm_num : (0 : ℝ) < 1 / 1000).trans_le ha.a1.1
  have h6 : 0 < a.a6 := (by norm_num : (0 : ℝ) < 1 / 10).trans_le ha.a6.1
  have hm : 0 < nonlinearMean a c p :=
    mul_pos hc.mean (NormalizedLogLink.link_pos _ _ h1 (linearPredictor_pos a c p ha hc hp))
  refine ⟨hm, ?_⟩
  exact add_pos_of_pos_of_nonneg (mul_pos (mul_pos h6 hc.spread)
    (Real.rpow_pos_of_pos (div_pos hm hc.mean) _)) (mul_nonneg ha.a8.1 hp.meanDifference)

def fittedLaw (a : Coefficients) (c : Climatology) (p : Predictors) : Measure ℝ :=
  let μ := nonlinearMean a c p
  let σ := nonlinearSpread a c p μ
  ScheuererHamill2015CensoredGamma.law (μ ^ 2 / σ ^ 2) (σ ^ 2 / μ) c.shift

theorem fitted_probability (a : Coefficients) (c : Climatology) (p : Predictors)
    (ha : PublishedBounds a) (hc : PositiveClimatology c) (hp : ValidPredictors p) :
    IsProbabilityMeasure (fittedLaw a c p) := by
  obtain ⟨hm, hs⟩ := positive_mean_spread a c p ha hc hp
  let μ := nonlinearMean a c p
  let σ := nonlinearSpread a c p μ
  letI := GammaLaw.probability (μ ^ 2 / σ ^ 2) (σ ^ 2 / μ)⁻¹
    (div_pos (sq_pos_of_pos hm) (sq_pos_of_pos hs))
    (inv_pos.mpr (div_pos (sq_pos_of_pos hs) hm))
  exact LeftCensoredRealLaw.law_probability _ _

theorem fitted_score (a : Coefficients) (c : Climatology) (p : Predictors)
    (ha : PublishedBounds a) (hc : PositiveClimatology c) (hp : ValidPredictors p)
    (y : ℝ) (hy : 0 ≤ y) :
    let μ := nonlinearMean a c p
    let σ := nonlinearSpread a c p μ
    score (fittedLaw a c p) y =
      ScheuererHamill2015CensoredGammaCRPS.equationTenFormula (μ ^ 2 / σ ^ 2) (σ ^ 2 / μ) c.shift y := by
  obtain ⟨hm, hs⟩ := positive_mean_spread a c p ha hc hp
  exact ScheuererHamill2015CensoredGammaCRPS.equation_ten _ _ _ _
    (div_pos (sq_pos_of_pos hm) (sq_pos_of_pos hs)) (div_pos (sq_pos_of_pos hs) hm) hy

theorem neighborhood_fitted_score [Nonempty Member] (r : ℝ) (d : Cell → ℝ)
    (hr : 0 < r) (hclose : ∃ x, 0 ≤ d x ∧ d x < r)
    (forecast water : Cell → Member → ℝ)
    (hf : ∀ x j, 0 ≤ forecast x j) (hw : ∀ x j, 0 ≤ water x j)
    (a : Coefficients) (c : Climatology) (ha : PublishedBounds a) (hc : PositiveClimatology c)
    (y : ℝ) (hy : 0 ≤ y) :
    let p := neighborhoodPredictors r d forecast water
    let μ := nonlinearMean a c p
    let σ := nonlinearSpread a c p μ
    score (fittedLaw a c p) y =
      ScheuererHamill2015CensoredGammaCRPS.equationTenFormula (μ ^ 2 / σ ^ 2) (σ ^ 2 / μ) c.shift y := by
  exact fitted_score a c _ ha hc (neighborhoodPredictors_valid r d hr hclose forecast water hf hw) y hy

end

end GeoLean.Statistics.ScheuererHamill2015Regression
