import GeoLean.Statistics.EmpiricalQuantileMapping

/-!
# Scheuerer and Hamill (2015), quantile-map preprocessing

Section 4a uses the corresponding target quantile and a linear
approximation above the 90th percentile. The source rank convention
and the coefficients of the upper mapping must be supplied. The
conditional proofs use the inverse-CDF convention at positive levels.
-/

namespace GeoLean.Statistics.ScheuererHamill2015Preprocessing

open MeasureTheory ProbabilityTheory Set
open RealLawQuantile (quantile)
open WeightedEmpiricalQuantile (IsQuantile below)

noncomputable section

def upperTailCutoff : ℝ := 9 / 10

def adjustedDepth (G : Measure ℝ) (level raw intercept slope : ℝ) : ℝ :=
  if level ≤ upperTailCutoff then quantile G level else intercept + slope * raw

theorem cutoff_pos : 0 < upperTailCutoff := by norm_num [upperTailCutoff]

theorem cutoff_lt_one : upperTailCutoff < 1 := by norm_num [upperTailCutoff]

theorem adjustedDepth_eq_quantile (G : Measure ℝ) {level : ℝ} (raw intercept slope : ℝ)
    (h : level ≤ upperTailCutoff) : adjustedDepth G level raw intercept slope = quantile G level :=
  if_pos h

theorem adjustedDepth_eq_upper_tail (G : Measure ℝ) {level : ℝ} (raw intercept slope : ℝ)
    (h : upperTailCutoff < level) :
    adjustedDepth G level raw intercept slope = intercept + slope * raw :=
  if_neg h.not_ge

theorem adjustedDepth_gap_le_below_cutoff (G : Measure ℝ) {lo hi p q : ℝ}
    (raw intercept slope : ℝ) (hlo : 0 < lo) (hhi : hi ≤ upperTailCutoff)
    (hp : p ∈ Icc lo hi) (hq : q ∈ Icc lo hi) :
    |adjustedDepth G p raw intercept slope - adjustedDepth G q raw intercept slope| ≤
      quantile G hi - quantile G lo := by
  rw [adjustedDepth_eq_quantile G raw intercept slope (hp.2.trans hhi),
    adjustedDepth_eq_quantile G raw intercept slope (hq.2.trans hhi)]
  exact EmpiricalQuantileMapping.target_quantile_gap_le G hlo (hhi.trans_lt cutoff_lt_one) hp hq

theorem upper_tail_error_le (G : Measure ℝ) {p q : ℝ}
    (hp : upperTailCutoff < p) (hq : upperTailCutoff < q)
    (x y intercept intercept' slope slope' : ℝ) :
    |adjustedDepth G p x intercept slope - adjustedDepth G q y intercept' slope'| ≤
      |intercept - intercept'| + |slope| * |x - y| + |slope - slope'| * |y| := by
  rw [adjustedDepth_eq_upper_tail G x intercept slope hp,
    adjustedDepth_eq_upper_tail G y intercept' slope' hq]
  calc
    |intercept + slope * x - (intercept' + slope' * y)| =
        |(intercept - intercept') + (slope * (x - y) + (slope - slope') * y)| := by
      congr 1
      ring
    _ ≤ |intercept - intercept'| + |slope * (x - y) + (slope - slope') * y| := abs_add_le _ _
    _ ≤ |intercept - intercept'| + (|slope * (x - y)| + |(slope - slope') * y|) :=
      add_le_add_left (abs_add_le _ _) _
    _ = _ := by rw [abs_mul, abs_mul, add_assoc]

variable {Cell Member Sample : Type*} [Fintype Sample]

structure ForecastRanks (weight : Sample → ℝ) (training : Cell → Sample → ℝ)
    (raw level : Cell → Member → ℝ) : Prop where
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  compatible : ∀ x j, IsQuantile weight (training x) (level x j) (raw x j)

theorem compatible_level_mem {weight : Sample → ℝ} {training : Cell → Sample → ℝ}
    {raw level : Cell → Member → ℝ} (h : ForecastRanks weight training raw level) (x : Cell) (j : Member) :
    level x j ∈ Ioc (0 : ℝ) 1 := by
  have hnonneg : 0 ≤ below weight (training x) (raw x j) :=
    Finset.sum_nonneg (fun i _ => h.weight_nonneg i)
  have hcdf := EmpiricalQuantileMapping.cdf_eq_cumulative weight (training x)
    h.weight_nonneg h.weight_sum (raw x j)
  exact ⟨hnonneg.trans_lt (h.compatible x j).1,
    (h.compatible x j).2.trans (hcdf ▸ cdf_le_one _ _)⟩

theorem raw_eq_source_quantile_below_cutoff {weight : Sample → ℝ} {training : Cell → Sample → ℝ}
    {raw level : Cell → Member → ℝ} (h : ForecastRanks weight training raw level) (x : Cell) (j : Member)
    (hbelow : level x j ≤ upperTailCutoff) :
    quantile (WeightedFiniteLaw.law weight (training x)) (level x j) = raw x j :=
  EmpiricalQuantileMapping.quantile_eq_of_empirical_quantile weight (training x)
    h.weight_nonneg h.weight_sum (compatible_level_mem h x j).1 (hbelow.trans_lt cutoff_lt_one)
    (h.compatible x j)

theorem adjusted_depth_nonneg {raw level : Cell → Member → ℝ}
    (hlevel : ∀ x j, 0 < level x j)
    (G : Measure ℝ) [IsProbabilityMeasure G] (hsupport : ∀ t < 0, cdf G t = 0)
    (intercept slope : Cell → ℝ)
    (htail : ∀ x j, upperTailCutoff < level x j → 0 ≤ intercept x + slope x * raw x j)
    (x : Cell) (j : Member) : 0 ≤ adjustedDepth G (level x j) (raw x j) (intercept x) (slope x) := by
  by_cases hp : level x j ≤ upperTailCutoff
  · rw [adjustedDepth_eq_quantile G _ _ _ hp]
    exact EmpiricalQuantileMapping.target_quantile_nonneg G hsupport
      (hlevel x j) (hp.trans_lt cutoff_lt_one)
  · have hupper := lt_of_not_ge hp
    rw [adjustedDepth_eq_upper_tail G _ _ _ hupper]
    exact htail x j hupper

end

end GeoLean.Statistics.ScheuererHamill2015Preprocessing
