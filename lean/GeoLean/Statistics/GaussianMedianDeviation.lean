import GeoLean.Statistics.RealLawQuantile
import GeoLean.Statistics.TruncatedGaussianLaw

/-!
# Normal calibration of the median absolute deviation

The population median of `|X - m|` for `X` normal with mean `m` and
positive standard deviation `σ` is `σ` times the standard normal
75th percentile. The reciprocal percentile is the exact calibration.
-/

namespace GeoLean.Statistics.GaussianMedianDeviation

open MeasureTheory ProbabilityTheory Filter Set
open RealLawQuantile (quantile quantile_le_iff)
open scoped NNReal ENNReal

noncomputable section

private theorem continuous_cdf_of_noAtoms (μ : Measure ℝ) [IsProbabilityMeasure μ] [NoAtoms μ] :
    Continuous (cdf μ : ℝ → ℝ) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply (monotone_cdf μ).continuousAt_iff_leftLim_eq_rightLim.2
  have h := (cdf μ).measure_singleton x
  rw [measure_cdf μ, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  have hl := le_antisymm ((monotone_cdf μ).leftLim_le (le_refl x)) h
  rw [hl, (cdf μ).rightLim_eq]

private theorem gaussian_cdf_strictMono (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    StrictMono (cdf (gaussianReal m v)) := by
  intro x y hxy
  have hpos : 0 < gaussianReal m v (Ioc x y) := by
    by_contra! h
    have hz := gaussianReal_absolutelyContinuous' m hv (nonpos_iff_eq_zero.mp h)
    rw [Real.volume_Ioc] at hz
    exact (ne_of_gt (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy))) hz
  rw [← measure_cdf (gaussianReal m v), StieltjesFunction.measure_Ioc] at hpos
  exact sub_pos.mp (ENNReal.ofReal_pos.mp hpos)

private theorem gaussian_cdf_reflect (v : ℝ≥0) (hv : v ≠ 0) (t : ℝ) :
    cdf (gaussianReal 0 v) (-t) = 1 - cdf (gaussianReal 0 v) t := by
  have h := TruncatedGaussianLaw.tail_eq_reflected_cdf 0 v hv t
  rw [neg_zero, ContinuousRankedProbabilityScore.cdf, ← cdf_eq_real] at h
  rw [← h, TruncatedGaussianLaw.tail, ← compl_Iic, measureReal_compl measurableSet_Iic,
    measureReal_univ_eq_one, cdf_eq_real]

private theorem standard_cdf_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  have h := gaussian_cdf_reflect 1 one_ne_zero 0
  rw [neg_zero] at h
  linarith

/-- The calibration percentile is specified by its exact probability,
independent of any rounded numerical value. -/
def standardQuartile : ℝ := quantile (gaussianReal 0 1) (3 / 4)

theorem standardQuartile_cdf : cdf (gaussianReal 0 1) standardQuartile = 3 / 4 := by
  let μ := gaussianReal 0 1
  letI : NoAtoms μ := noAtoms_gaussianReal (μ := 0) one_ne_zero
  have hcont := continuous_cdf_of_noAtoms μ
  have hmono := gaussian_cdf_strictMono 0 1 one_ne_zero
  obtain ⟨b, hb⟩ := ((tendsto_order.1 (tendsto_cdf_atTop μ)).1 (3 / 4) (by norm_num)).exists
  have h₀ : (0 : ℝ) ≤ b := by
    by_contra! hn
    have hc := (monotone_cdf μ) hn.le
    change cdf (gaussianReal 0 1) b ≤ cdf (gaussianReal 0 1) 0 at hc
    rw [standard_cdf_zero] at hc
    linarith
  obtain ⟨q, _, hq⟩ := intermediate_value_Icc h₀ hcont.continuousOn
    (show (3 / 4 : ℝ) ∈ Icc (cdf μ 0) (cdf μ b) from ⟨by
      change cdf (gaussianReal 0 1) 0 ≤ _
      rw [standard_cdf_zero]
      norm_num, hb.le⟩)
  have ht (x : ℝ) := quantile_le_iff μ (3 / 4) (by norm_num) (by norm_num) x
  have he : standardQuartile = q := by
    refine le_antisymm ((ht q).2 hq.ge) ?_
    by_contra! hn
    have hp := (ht standardQuartile).1 le_rfl
    have hlt := hmono hn
    change cdf μ standardQuartile < cdf μ q at hlt
    linarith
  rw [he]
  exact hq

theorem standardQuartile_pos : 0 < standardQuartile := by
  by_contra! hn
  have h := monotone_cdf (gaussianReal 0 1) hn
  rw [standardQuartile_cdf, standard_cdf_zero] at h
  norm_num at h

/-- CDF of the absolute deviation from the Gaussian center. -/
theorem absolute_cdf (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    cdf ((gaussianReal m v).map (fun z => |z - m|)) t =
      2 * cdf (gaussianReal 0 1) (t / Real.sqrt v) - 1 := by
  letI := Measure.isProbabilityMeasure_map (μ := gaussianReal m v)
    (show Measurable (fun z : ℝ => |z - m|) by fun_prop).aemeasurable
  letI := Measure.isProbabilityMeasure_map (μ := gaussianReal 0 v) continuous_abs.measurable.aemeasurable
  letI : NoAtoms (gaussianReal 0 v) := noAtoms_gaussianReal (μ := 0) hv
  rw [show (fun z : ℝ => |z - m|) = abs ∘ (fun z => z - m) from rfl,
    ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_sub_const, sub_self,
    cdf_eq_real, Measure.real, Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : abs ⁻¹' Iic t = Icc (-t) t := by
    ext x
    change |x| ≤ t ↔ -t ≤ x ∧ x ≤ t
    exact abs_le
  rw [hpre, measure_congr Ioc_ae_eq_Icc.symm]
  change (gaussianReal 0 v).real (Ioc (-t) t) = _
  rw [← Iic_diff_Iic, measureReal_diff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
    ← cdf_eq_real, ← cdf_eq_real, gaussian_cdf_reflect v hv t]
  have h := GaussianTruncatedMoments.cdf_eq_standard 0 t v hv
  simp only [ContinuousRankedProbabilityScore.cdf, ← cdf_eq_real, sub_zero] at h
  rw [h]
  ring

/-- The centered normal population MAD scales linearly with standard deviation. -/
theorem population_mad (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    quantile ((gaussianReal m v).map (fun z => |z - m|)) (1 / 2) =
      Real.sqrt v * standardQuartile := by
  let F := (gaussianReal m v).map (fun z => |z - m|)
  letI : IsProbabilityMeasure F := Measure.isProbabilityMeasure_map
    (show Measurable (fun z : ℝ => |z - m|) by fun_prop).aemeasurable
  have hσ : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast pos_iff_ne_zero.mpr hv)
  let p := Real.sqrt (v : ℝ) * standardQuartile
  have hp : 0 < p := mul_pos hσ standardQuartile_pos
  have hF : cdf F p = 1 / 2 := by
    rw [absolute_cdf m v hv p hp.le, show p / Real.sqrt v = standardQuartile by
      dsimp [p]; field_simp [hσ.ne'], standardQuartile_cdf]
    norm_num
  have hquant (x : ℝ) := quantile_le_iff F (1 / 2) (by norm_num) (by norm_num) x
  refine le_antisymm ((hquant p).2 hF.ge) ?_
  by_contra! hlt
  let q := quantile F (1 / 2)
  have hq := (hquant q).1 le_rfl
  have hq₀ : 0 ≤ q := by
    by_contra! hqneg
    have hz : cdf F q = 0 := by
      have hpre : (fun z : ℝ => |z - m|) ⁻¹' Iic q = ∅ := by
        ext z
        simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false]
        exact not_le_of_gt (hqneg.trans_le (abs_nonneg _))
      rw [cdf_eq_real, Measure.real]
      unfold F
      rw [Measure.map_apply (by fun_prop) measurableSet_Iic,
        hpre, measure_empty, ENNReal.toReal_zero]
    linarith
  have hqp : q / Real.sqrt v < standardQuartile := by
    exact (div_lt_iff₀ hσ).2 (by simpa only [p, mul_comm] using hlt)
  have hlt' := gaussian_cdf_strictMono 0 1 one_ne_zero hqp
  rw [standardQuartile_cdf] at hlt'
  rw [absolute_cdf m v hv q hq₀] at hq
  linarith

def calibration : ℝ := standardQuartile⁻¹

theorem calibrated_mad_eq_stddev (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    calibration * quantile ((gaussianReal m v).map (fun z => |z - m|)) (1 / 2) = Real.sqrt v := by
  rw [population_mad m v hv, calibration]
  field_simp [standardQuartile_pos.ne']

end

end GeoLean.Statistics.GaussianMedianDeviation
