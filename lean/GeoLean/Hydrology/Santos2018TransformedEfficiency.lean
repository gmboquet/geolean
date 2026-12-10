import GeoLean.Statistics.LogRatioResidual
import GeoLean.Statistics.PairedAffineInvariance
import GeoLean.Statistics.ReferencedBoxCox

/-!
# Unit changes in Santos, Thirel and Perrin (2018)

DOI `10.5194/hess-22-4583-2018`, pp. 4584–4589. The paired records contain
fixed observations and model outputs. Positive unit factors are common to
both. Model calibration and the empirical catchment results are separate.
-/

namespace GeoLean.Hydrology.Santos2018TransformedEfficiency

open GeoLean.Statistics.ForecastEfficiency
open GeoLean.Statistics.AffineForecastScores (affine mean_affine variance_affine)
open GeoLean.Statistics.PairedAffineInvariance
open GeoLean.Statistics.ReferencedBoxCox (transform transform_common_scale)
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

noncomputable def logFlows (flows : Index → ℝ) : Index → ℝ := Real.log ∘ flows

omit [Fintype Index] [Nonempty Index] in
theorem log_common_scale (flows : Index → ℝ) (hf : ∀ i, 0 < flows i)
    {gain : ℝ} (hg : 0 < gain) :
    logFlows (affine gain 0 flows) = affine 1 (Real.log gain) (logFlows flows) := by
  funext i
  simp [logFlows, affine, Real.log_mul hg.ne' (hf i).ne', add_comm]

/-- Eq. (7), with `gain = 1000` for conversion from cubic metres to litres. -/
theorem log_mean_common_scale (flows : Index → ℝ) (hf : ∀ i, 0 < flows i)
    {gain : ℝ} (hg : 0 < gain) :
    mean (logFlows (affine gain 0 flows)) = Real.log gain + mean (logFlows flows) := by
  rw [log_common_scale flows hf hg, mean_affine, one_mul, add_comm]

/-- Section 3.2: the pointwise log ratio preserves the squared residual,
and the common log shift also preserves the observed variance. -/
theorem log_nse_common_scale (sim obs : Index → ℝ) (hs : ∀ i, 0 < sim i)
    (ho : ∀ i, 0 < obs i) {gain : ℝ} (hg : 0 < gain) :
    nse (logFlows (affine gain 0 sim)) (logFlows (affine gain 0 obs)) =
      nse (logFlows sim) (logFlows obs) := by
  have hmse : mse (logFlows (affine gain 0 sim)) (logFlows (affine gain 0 obs)) =
      mse (logFlows sim) (logFlows obs) := by
    unfold mse
    apply Finset.expect_congr rfl
    intro i _
    simp only [logFlows, affine, add_zero, Function.comp_apply]
    rw [GeoLean.Statistics.LogRatioResidual.log_residual_mul (ho i) (hs i) hg]
  rw [nse, nse, hmse, log_common_scale obs ho hg, variance_affine, one_pow, one_mul]

/-- Section 4.2 adds the same fraction of the observed mean to both series.
If that offset is converted with the observations, zero flows are allowed. -/
theorem log_nse_with_observed_mean_offset (sim obs : Index → ℝ)
    (hs : ∀ i, 0 ≤ sim i) (ho : ∀ i, 0 ≤ obs i) (hm : 0 < mean obs)
    {fraction gain : ℝ} (hf : 0 < fraction) (hg : 0 < gain) :
    let corrected (reference series : Index → ℝ) := affine 1 (fraction * mean reference) series
    nse (logFlows (corrected (affine gain 0 obs) (affine gain 0 sim)))
        (logFlows (corrected (affine gain 0 obs) (affine gain 0 obs))) =
      nse (logFlows (corrected obs sim)) (logFlows (corrected obs obs)) := by
  dsimp only
  have hcomm (series : Index → ℝ) :
      affine 1 (fraction * mean (affine gain 0 obs)) (affine gain 0 series) =
        affine gain 0 (affine 1 (fraction * mean obs) series) := by
    rw [mean_affine]
    funext i
    simp only [affine]
    ring
  rw [hcomm sim, hcomm obs]
  have hpositive (series : Index → ℝ) (h : ∀ i, 0 ≤ series i) (i : Index) :
      0 < affine 1 (fraction * mean obs) series i := by
    simpa [affine] using add_pos_of_nonneg_of_pos (h i) (mul_pos hf hm)
  exact log_nse_common_scale _ _ (hpositive sim hs) (hpositive obs ho) hg

/-- Eqs. (4)–(8): the bias and CV ratios pick up the mean shift while
the standard-deviation ratio and Pearson correlation are preserved. -/
theorem log_kge_components_common_scale (sim obs : Index → ℝ)
    (hs : ∀ i, 0 < sim i) (ho : ∀ i, 0 < obs i) {gain : ℝ} (hg : 0 < gain) :
    let s := logFlows sim
    let o := logFlows obs
    let s' := logFlows (affine gain 0 sim)
    let o' := logFlows (affine gain 0 obs)
    let shift := Real.log gain
    mean s' / mean o' = (shift + mean s) / (shift + mean o) ∧
      cvRatio s' o' = ((shift + mean o) * standardDeviation s) /
        (standardDeviation o * (shift + mean s)) ∧
      standardDeviation s' / standardDeviation o' = standardDeviation s / standardDeviation o ∧
      pearson s' o' = pearson s o := by
  dsimp only
  have hsd (flows : Index → ℝ) (hf : ∀ i, 0 < flows i) :
      standardDeviation (logFlows (affine gain 0 flows)) = standardDeviation (logFlows flows) := by
    rw [log_common_scale flows hf hg, sd_common_affine _ zero_le_one, one_mul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [log_mean_common_scale sim hs hg, log_mean_common_scale obs ho hg]
  · rw [cvRatio, log_mean_common_scale sim hs hg, log_mean_common_scale obs ho hg,
      hsd sim hs, hsd obs ho]
  · rw [hsd sim hs, hsd obs ho]
  · rw [log_common_scale sim hs hg, log_common_scale obs ho hg, pearson_common_affine _ _ zero_lt_one]

/-- Eq. (9) fixes the reference to the numerical value one. Changing the
data units while leaving that reference fixed adds a transformed offset. -/
theorem classical_box_cox_scale {exponent value gain : ℝ} (he : exponent ≠ 0)
    (hv : 0 ≤ value) (hg : 0 < gain) :
    transform exponent 1 (gain * value) =
      gain ^ exponent * transform exponent 1 value + (gain ^ exponent - 1) / exponent := by
  simp only [transform, Real.one_rpow, Real.mul_rpow hg.le hv]
  field_simp
  ring

/-- Eq. (10) uses a reference equal to one hundredth of the observed mean. -/
noncomputable def modifiedBoxCox (exponent : ℝ) (obs flows : Index → ℝ) : Index → ℝ :=
  fun i => transform exponent (mean obs / 100) (flows i)

theorem modified_box_cox_common_scale (exponent : ℝ) (obs flows : Index → ℝ)
    (ho : 0 ≤ mean obs) (hf : ∀ i, 0 ≤ flows i) {gain : ℝ} (hg : 0 < gain) :
    modifiedBoxCox exponent (affine gain 0 obs) (affine gain 0 flows) =
      affine (gain ^ exponent) 0 (modifiedBoxCox exponent obs flows) := by
  funext i
  simp only [modifiedBoxCox, mean_affine, affine, add_zero, mul_div_assoc]
  exact transform_common_scale hg.le (hf i) (by positivity) exponent

/-- Section 5.4. Eq. (10) induces a common positive gain in transformed space. -/
theorem modified_box_cox_scores_common_scale (exponent : ℝ)
    (sim obs : Index → ℝ) (hs : ∀ i, 0 ≤ sim i) (ho : ∀ i, 0 ≤ obs i)
    (hm : 0 ≤ mean obs) {gain : ℝ} (hg : 0 < gain) :
    let s := modifiedBoxCox exponent obs sim
    let o := modifiedBoxCox exponent obs obs
    let s' := modifiedBoxCox exponent (affine gain 0 obs) (affine gain 0 sim)
    let o' := modifiedBoxCox exponent (affine gain 0 obs) (affine gain 0 obs)
    pairedKge s' o' = pairedKge s o ∧ pairedKgePrime s' o' = pairedKgePrime s o := by
  dsimp only
  rw [modified_box_cox_common_scale exponent obs sim hm hs hg,
    modified_box_cox_common_scale exponent obs obs hm ho hg]
  have hg' := Real.rpow_pos_of_pos hg exponent
  exact ⟨pairedKge_common_scale _ _ hg', pairedKgePrime_common_scale _ _ hg'⟩

/-- Zero of the transformed *mean*. The mean of powered flows need not
equal the corresponding power of the mean of the raw flows. -/
theorem modified_box_cox_mean_zero_iff {exponent : ℝ} (he : exponent ≠ 0)
    (obs flows : Index → ℝ) :
    mean (modifiedBoxCox exponent obs flows) = 0 ↔
      mean (fun i => flows i ^ exponent) = (mean obs / 100) ^ exponent := by
  change (𝔼 i, (flows i ^ exponent - (mean obs / 100) ^ exponent) * exponent⁻¹) = 0 ↔ _
  rw [← Finset.expect_mul, Finset.expect_sub_distrib, Fintype.expect_const,
    mul_eq_zero, inv_eq_zero, or_iff_left he, sub_eq_zero]
  rfl

/-- Eq. (3) uses the product of *variances* as printed. -/
noncomputable def printedCorrelation (sim obs : Index → ℝ) : ℝ :=
  covariance sim obs / (standardDeviation obs ^ 2 * standardDeviation sim ^ 2)

theorem printed_correlation_common_scale (sim obs : Index → ℝ) {gain : ℝ}
    (hg : 0 < gain) :
    printedCorrelation (affine gain 0 sim) (affine gain 0 obs) =
      printedCorrelation sim obs / gain ^ 2 := by
  rw [printedCorrelation, printedCorrelation, covariance_common_affine,
    sd_common_affine _ hg.le, sd_common_affine _ hg.le]
  set cov := covariance sim obs
  set so := standardDeviation obs
  set ss := standardDeviation sim
  rw [show (gain * so) ^ 2 * (gain * ss) ^ 2 =
    gain ^ 2 * ((so ^ 2 * ss ^ 2) * gain ^ 2) by ring,
    mul_div_mul_left _ _ (pow_ne_zero _ hg.ne'), ← div_div]

/-- Even for identical positive nonconstant flows, the printed Eq. (3)
does not agree with its verbal definition as Pearson correlation. -/
theorem printed_correlation_counterexample :
    let obs : Fin 2 → ℝ := ![1, 5]
    printedCorrelation obs obs = 1 / 4 ∧ pearson obs obs = 1 := by
  dsimp only
  have hv : variance (![1, 5] : Fin 2 → ℝ) = 4 := by
    norm_num [variance, mean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  have hd : standardDeviation (![1, 5] : Fin 2 → ℝ) = 2 := by
    rw [standardDeviation, hv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hc : covariance (![1, 5] : Fin 2 → ℝ) ![1, 5] = 4 := by
    norm_num [covariance, mean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]
  norm_num [printedCorrelation, pearson, hv, hd, hc]

/-- Figure 5's mechanism on a nonconstant two-observation example. The
input series are positive, and the log computations are exact. -/
theorem log_kge_changes_with_units :
    let sim : Fin 2 → ℝ := fun i => Real.exp ((![2, 4] : Fin 2 → ℝ) i)
    let obs : Fin 2 → ℝ := fun i => Real.exp ((![1, 3] : Fin 2 → ℝ) i)
    let s := logFlows sim
    let o := logFlows obs
    let s' := logFlows (affine (Real.exp 1) 0 sim)
    let o' := logFlows (affine (Real.exp 1) 0 obs)
    pairedKge s o = some (1 / 2) ∧ pairedKge s' o' = some (2 / 3) ∧
      pairedKgePrime s o = some (1 - Real.sqrt (13 / 36)) ∧
      pairedKgePrime s' o' = some (7 / 12) ∧
      pairedKgePrime s o ≠ pairedKgePrime s' o' := by
  dsimp only
  rw [log_common_scale _ (fun _ => Real.exp_pos _) (Real.exp_pos _),
    log_common_scale _ (fun _ => Real.exp_pos _) (Real.exp_pos _), Real.log_exp]
  simp only [logFlows, Function.comp_def, Real.log_exp]
  have hshiftS : affine 1 1 (![2, 4] : Fin 2 → ℝ) = ![3, 5] := by
    ext i
    fin_cases i <;> norm_num [affine]
  have hshiftO : affine 1 1 (![1, 3] : Fin 2 → ℝ) = ![2, 4] := by
    ext i
    fin_cases i <;> norm_num [affine]
  rw [hshiftS, hshiftO]
  have hroot : Real.sqrt (25 / 144 : ℝ) = 5 / 12 := by
    rw [show (25 / 144 : ℝ) = (5 / 12) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hneq : Real.sqrt (13 / 36 : ℝ) ≠ 5 / 12 := by
    rw [← hroot]
    exact ne_of_gt (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hvaluation :
      pairedKge (![2, 4] : Fin 2 → ℝ) ![1, 3] = some (1 / 2) ∧
      pairedKge (![3, 5] : Fin 2 → ℝ) ![2, 4] = some (2 / 3) ∧
      pairedKgePrime (![2, 4] : Fin 2 → ℝ) ![1, 3] = some (1 - Real.sqrt (13 / 36)) ∧
      pairedKgePrime (![3, 5] : Fin 2 → ℝ) ![2, 4] = some (7 / 12) := by
    norm_num [pairedKge, pairedKgePrime, pearson, cvRatio, standardDeviation, variance,
      covariance, mean, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, kgeComponents,
      ← Real.sqrt_sq_eq_abs]
  obtain ⟨ha, hb, hc, hd⟩ := hvaluation
  refine ⟨ha, hb, hc, hd, ?_⟩
  rw [hc, hd]
  intro h
  have hr := Option.some.inj h
  apply hneq
  linarith

end GeoLean.Hydrology.Santos2018TransformedEfficiency
