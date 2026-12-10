import GeoLean.Statistics.QuantileDeltaMapping
import GeoLean.Statistics.EmpiricalQuantileMapping

/-!
# Cannon, Sobie and Murdock (2015), quantile delta mapping

Eqs. (1)–(2) apply ordinary and detrended quantile mapping. Eqs. (3)–(6)
translate the historical observation quantile using the projected model
change. The ratio identity uses a matched level and positive baselines.
-/

namespace GeoLean.Statistics.Cannon2015QuantileDeltaMapping

open MeasureTheory ProbabilityTheory Set
open RealLawQuantile (quantile)
open QuantileDeltaMapping (relative relative_change)

noncomputable section

def equationOne (modelHistory obsHistory : Measure ℝ) (x : ℝ) : ℝ :=
  quantile obsHistory (cdf modelHistory x)

def equationTwo (modelHistory obsHistory : Measure ℝ) (x historicalMean projectedMean : ℝ) : ℝ :=
  equationOne modelHistory obsHistory (historicalMean * x / projectedMean) * (projectedMean / historicalMean)

def equationThree (projection : Measure ℝ) (x : ℝ) : ℝ := cdf projection x

def equationFour (modelHistory projection : Measure ℝ) (x : ℝ) : ℝ :=
  x / quantile modelHistory (equationThree projection x)

def equationFive (obsHistory projection : Measure ℝ) (x : ℝ) : ℝ :=
  quantile obsHistory (equationThree projection x)

def equationSix (modelHistory obsHistory projection : Measure ℝ) (x : ℝ) : ℝ :=
  relative x (quantile modelHistory (equationThree projection x)) (equationFive obsHistory projection x)

def equationA4 (modelHistory obsHistory projection : Measure ℝ) (x : ℝ) : ℝ :=
  QuantileDeltaMapping.absolute x (quantile modelHistory (equationThree projection x))
    (equationFive obsHistory projection x)

theorem appendix_a_preserves_quantile_difference (modelHistory obsHistory projection : Measure ℝ) (x : ℝ)
    (hprojected : quantile projection (equationThree projection x) = x) :
    equationA4 modelHistory obsHistory projection x - equationFive obsHistory projection x =
      quantile projection (equationThree projection x) - quantile modelHistory (equationThree projection x) := by
  rw [equationA4, QuantileDeltaMapping.absolute_change, hprojected]

theorem detrended_eq_qm_of_equal_means (modelHistory obsHistory : Measure ℝ) (x mean : ℝ)
    (h : mean ≠ 0) : equationTwo modelHistory obsHistory x mean mean = equationOne modelHistory obsHistory x := by
  unfold equationTwo
  rw [mul_comm mean x, mul_div_cancel_right₀ _ h, div_self h, mul_one]

theorem delta_eq_quantile_ratio (modelHistory projection : Measure ℝ) (x : ℝ)
    (h : quantile projection (equationThree projection x) = x) :
    equationFour modelHistory projection x =
      quantile projection (equationThree projection x) / quantile modelHistory (equationThree projection x) := by
  rw [equationFour, h]

theorem equation_six_preserves_quantile_ratio (modelHistory obsHistory projection : Measure ℝ) (x : ℝ)
    (hprojected : quantile projection (equationThree projection x) = x)
    (_hmodeled : 0 < quantile modelHistory (equationThree projection x))
    (hobs : 0 < equationFive obsHistory projection x) :
    equationSix modelHistory obsHistory projection x / equationFive obsHistory projection x =
      quantile projection (equationThree projection x) / quantile modelHistory (equationThree projection x) := by
  exact (relative_change x _ _ hobs.ne').trans (delta_eq_quantile_ratio modelHistory projection x hprojected)

theorem empirical_projection_rank {I : Type*} [Fintype I] (w sample : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (x : ℝ)
    (hrank : equationThree (WeightedFiniteLaw.law w sample) x ∈ Ioo (0 : ℝ) 1)
    (hcompat : WeightedEmpiricalQuantile.IsQuantile w sample (equationThree (WeightedFiniteLaw.law w sample) x) x) :
    quantile (WeightedFiniteLaw.law w sample) (equationThree (WeightedFiniteLaw.law w sample) x) = x :=
  EmpiricalQuantileMapping.quantile_eq_of_empirical_quantile w sample hw hsum hrank.1 hrank.2 hcompat

theorem qdm_reduces_to_qm (modelHistory obsHistory : Measure ℝ) (x : ℝ)
    (h : quantile modelHistory (cdf modelHistory x) = x) (hpos : 0 < x) :
    equationSix modelHistory obsHistory modelHistory x = equationOne modelHistory obsHistory x := by
  unfold equationSix equationThree
  rw [h, QuantileDeltaMapping.relative_stationary x _ hpos.ne']
  rfl

theorem capped_ratio_can_change_delta :
    QuantileDeltaMapping.applyTrace (1 / 20)
        (1 * QuantileDeltaMapping.capRelativeChange 10 (1 / 4) 2 (1 / 2)) ≠
      relative 10 (1 / 4) 1 := by
  norm_num [QuantileDeltaMapping.applyTrace, QuantileDeltaMapping.capRelativeChange, relative]

theorem figure_one_rank_is_interior :
    (99 / 100 : ℝ) ∈ Ioo 0 1 ∧ (99 / 100 : ℝ) ≠ 0 ∧ (99 / 100 : ℝ) ≠ 1 := by
  norm_num

theorem printed_figure_one :
    relative (365 / 10) (285 / 10) (226 / 10) = 8249 / 285 ∧
      2885 / 100 ≤ relative (365 / 10) (285 / 10) (226 / 10) ∧
      relative (365 / 10) (285 / 10) (226 / 10) < 2895 / 100 := by
  norm_num [relative]

end

end GeoLean.Statistics.Cannon2015QuantileDeltaMapping
