import GeoLean.Statistics.EfficiencyOptimization

/-!
# Paired runoff efficiency in Gupta, Kling, Yilmaz and Martinez (2009)

DOI 10.1016/j.jhydrol.2009.08.003, journal pages 80–83. The finite record
uses the same paired time indices for both series. The positive sample
variances and the nonzero observed mean in the KGE result are domain guards.
The HBV and HyMod experiments supply records to these equations.
-/

namespace GeoLean.Hydrology.Gupta2009Efficiency

open GeoLean.Statistics.ForecastEfficiency
open GeoLean.Statistics.EfficiencyOptimization
open GeoLean.Statistics.AffineForecastScores (affine mean_affine variance_affine scaledKge)
open GeoLean.Statistics.PairedLeastSquares (centered fitted gradient)
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

theorem equations_1_to_4 (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    let a := standardDeviation sim / standardDeviation obs
    let b := (mean sim - mean obs) / standardDeviation obs
    let r := pearson sim obs
    mse sim obs = (∑ i, (sim i - obs i) ^ 2) / Fintype.card Index ∧
      nse sim obs = 1 - mse sim obs / variance obs ∧
      nse sim obs = r ^ 2 - (r - a) ^ 2 - b ^ 2 ∧
      nse sim obs = 2 * a * r - a ^ 2 - b ^ 2 := by
  dsimp only
  refine ⟨Fintype.expect_eq_sum_div_card _, rfl, ?_, nse_eq_nseAt sim obs hs ho⟩
  rw [nse_eq_nseAt sim obs hs ho, nse_completed_square]

noncomputable def mseTerms (sim obs : Index → ℝ) : Fin 3 → ℝ :=
  ![2 * standardDeviation sim * standardDeviation obs * (1 - pearson sim obs),
    (standardDeviation sim - standardDeviation obs) ^ 2,
    (mean sim - mean obs) ^ 2]

theorem equations_5_and_6 (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) (hmse : 0 < mse sim obs) :
    let terms := mseTerms sim obs
    mse sim obs = (∑ i, terms i) ∧ (∑ i, terms i / mse sim obs) = 1 ∧
      ∀ i, 0 ≤ terms i / mse sim obs := by
  have hsum : mse sim obs = (∑ i, mseTerms sim obs i) := by
    simpa [Fin.sum_univ_three, mseTerms] using nse_mse_components sim obs hs ho
  have hr := (abs_le.mp (pearson_abs_le_one sim obs hs ho)).2
  have hnonneg : ∀ i, 0 ≤ mseTerms sim obs i := by
    intro i
    fin_cases i
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)) (sub_nonneg.mpr hr)
    · exact sq_nonneg _
    · exact sq_nonneg _
  rw [hsum] at hmse
  exact ⟨hsum, by simpa only [hsum] using
    normalized_nonnegative_shares (mseTerms sim obs) hnonneg hmse⟩

/-- Positive rescaling about the observed mean preserves correlation and
rescales both the variability ratio and the normalized signed bias. -/
theorem equations_7_and_8 (sim obs : Index → ℝ) (c : ℝ)
    (hc : 0 < c) (hs : 0 < variance sim) (ho : 0 < variance obs) :
    let adjusted : Index → ℝ := fun i => c * (obs i - mean obs) + mean obs
    let a := standardDeviation sim / standardDeviation obs
    let b := (mean sim - mean obs) / standardDeviation obs
    let r := pearson sim obs
    mean adjusted = mean obs ∧ pearson sim adjusted = r ∧
      nse sim adjusted = 2 * a * r / c - a ^ 2 / c ^ 2 - b ^ 2 / c ^ 2 := by
  let shift := mean obs - c * mean obs
  have hadj : (fun i => c * (obs i - mean obs) + mean obs) = affine c shift obs := by
    funext i
    unfold affine shift
    ring
  have hmean : mean (affine c shift obs) = mean obs := by simp [mean_affine, shift]
  have hvar : 0 < variance (affine c shift obs) := by
    rw [variance_affine]
    exact mul_pos (pow_pos hc _) ho
  obtain ⟨hsd, hcorr⟩ := moments_of_affine_observations sim obs c shift hc hs ho
  dsimp only
  rw [hadj]
  refine ⟨hmean, hcorr, ?_⟩
  rw [nse_eq_nseAt sim (affine c shift obs) hs hvar, hmean, hcorr, hsd, nseAt]
  have ho' : 0 < standardDeviation obs := Real.sqrt_pos.2 ho
  field_simp [hc.ne', ho'.ne']

theorem corrected_optimum (r a b : ℝ) (hr : 0 < r) :
    nseAt r (a / (1 / r)) (b / (1 / r)) ≤ r ^ 2 ∧
      (nseAt r (a / (1 / r)) (b / (1 / r)) = r ^ 2 ↔ a = 1 ∧ b = 0) := by
  rw [one_div, div_inv_eq_mul, div_inv_eq_mul, nse_attains_potential_iff]
  exact ⟨nse_potential _ _ _, by simp [mul_eq_zero, hr.ne', mul_eq_right₀ hr.ne']⟩

noncomputable def kgeTerms (r a b : ℝ) : Fin 3 → ℝ :=
  ![(r - 1) ^ 2, (a - 1) ^ 2, (b - 1) ^ 2]

omit [Nonempty Index] in
theorem equations_9_to_11 (sim obs : Index → ℝ) (sr sa sb : ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) (hm : mean obs ≠ 0) :
    let r := pearson sim obs
    let a := standardDeviation sim / standardDeviation obs
    let b := mean sim / mean obs
    let terms := kgeTerms r a b
    pairedKge sim obs = some (1 - Real.sqrt (∑ i, terms i)) ∧
      scaledKge sr sa sb r a b ≤ 1 - |sr * (r - 1)| ∧
      (0 < (∑ i, terms i) →
        (∑ i, terms i / (∑ j, terms j)) = 1 ∧
          ∀ i, 0 ≤ terms i / (∑ j, terms j)) := by
  dsimp only
  refine ⟨?_, scaledKge_le_correlation_bound _ _ _ _ _ _, ?_⟩
  · have hsd : 0 < standardDeviation sim ∧ 0 < standardDeviation obs ∧ mean obs ≠ 0 :=
      ⟨Real.sqrt_pos.2 hs, Real.sqrt_pos.2 ho, hm⟩
    simp [pairedKge, hsd, kgeComponents, Fin.sum_univ_three, kgeTerms]
  · apply normalized_nonnegative_shares
    intro i
    fin_cases i <;> exact sq_nonneg _

/-- The NSE penalty for conditional bias vanishes precisely at a unit
observed-on-simulated slope. Coincidence with the identity line also
requires equality of the sample means. -/
theorem regression_consequences (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    let r := pearson sim obs
    let a := standardDeviation sim / standardDeviation obs
    (r - a) ^ 2 = 0 ↔ gradient sim obs = 1 := by
  have ha : 0 < standardDeviation sim / standardDeviation obs :=
    div_pos (Real.sqrt_pos.2 hs) (Real.sqrt_pos.2 ho)
  dsimp only
  rw [(regression_gradients sim obs hs ho).1, div_eq_iff ha.ne', one_mul]
  exact ⟨fun h => sub_eq_zero.mp (pow_eq_zero h), fun h => by rw [h, sub_self, zero_pow (by decide)]⟩

theorem equations_12_to_14 (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    let r := pearson sim obs
    let a := standardDeviation sim / standardDeviation obs
    let ks := gradient sim obs
    let ko := gradient obs sim
    r ^ 2 = ks * ko ∧ ks = r / a ∧ ko = r * a := by
  obtain ⟨hks, hko, hproduct⟩ := regression_gradients sim obs hs ho
  exact ⟨hproduct.symm, hks, hko⟩

theorem regression_at_fixed_correlation_optima (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    let r := pearson sim obs
    let a := standardDeviation sim / standardDeviation obs
    (a = r → gradient sim obs = 1 ∧ gradient obs sim = r ^ 2) ∧
      (a = 1 → gradient sim obs = r ∧ gradient obs sim = r) := by
  have ha : 0 < standardDeviation sim / standardDeviation obs :=
    div_pos (Real.sqrt_pos.2 hs) (Real.sqrt_pos.2 ho)
  obtain ⟨hks, hko, _⟩ := regression_gradients sim obs hs ho
  dsimp only
  constructor
  · intro h
    have hr : pearson sim obs ≠ 0 := h ▸ ha.ne'
    rw [hks, hko, h, div_self hr, pow_two]
    exact ⟨rfl, rfl⟩
  · intro h
    simp [hks, hko, h]

omit [Nonempty Index] in
theorem fitted_peak_attenuation (obs sim : Index → ℝ)
    (hm : mean sim = mean obs) (hk : gradient obs sim < 1) (i : Index) :
    (mean obs < obs i → fitted obs sim i < obs i) ∧
      (obs i < mean obs → obs i < fitted obs sim i) := by
  unfold fitted centered
  rw [hm]
  constructor
  · intro hi
    nlinarith [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hi)]
  · intro hi
    nlinarith [mul_pos (sub_pos.mpr hk) (sub_pos.mpr hi)]

/-- The signed bias in Eq. (4) equals the principal square root of the
term in Eq. (3) only for a nonnegative bias. -/
theorem signed_bias_eq_sqrt_iff (bias : ℝ) :
    bias = Real.sqrt (bias ^ 2) ↔ 0 ≤ bias := by
  rw [Real.sqrt_sq_eq_abs, eq_comm, abs_eq_self]

/-- At fixed correlation one half and a half-weight on correlation, the
weighted KGE can exceed the correlation at unit variability and mean ratios. -/
theorem weighted_kge_exceeds_correlation :
    scaledKge (1 / 2) 1 1 (1 / 2) 1 1 = 3 / 4 ∧
      (1 / 2 : ℝ) < scaledKge (1 / 2) 1 1 (1 / 2) 1 1 := by
  have h := scaledKge_attains_correlation_bound (1 / 2) 1 1 (1 / 2)
  norm_num [abs_of_nonpos] at h
  rw [h]
  norm_num

/-- The weighted-score discrepancy occurs for positive paired measurements
with positive variances and a nonzero observed mean. -/
theorem paired_weighted_kge_exceeds_correlation :
    ∃ sim obs : Fin 4 → ℝ, (∀ i, 0 < sim i ∧ 0 < obs i) ∧
      0 < variance sim ∧ 0 < variance obs ∧ mean obs ≠ 0 ∧
      pearson sim obs = 1 / 2 ∧ standardDeviation sim / standardDeviation obs = 1 ∧
      mean sim / mean obs = 1 ∧
      pearson sim obs < scaledKge (1 / 2) 1 1 (pearson sim obs)
        (standardDeviation sim / standardDeviation obs) (mean sim / mean obs) := by
  let sim : Fin 4 → ℝ := ![3, 2, 1, 2]
  let obs : Fin 4 → ℝ := ![3, 1, 2, 2]
  have hsm : mean sim = 2 := by
    norm_num [mean, sim, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hom : mean obs = 2 := by
    norm_num [mean, obs, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hsv : variance sim = 1 / 2 := by
    norm_num [variance, hsm, sim, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hov : variance obs = 1 / 2 := by
    norm_num [variance, hom, obs, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hcov : covariance sim obs = 1 / 4 := by
    norm_num [covariance, hsm, hom, sim, obs, Fintype.expect_eq_sum_div_card, Fin.sum_univ_four,
      Matrix.cons_val_two, Matrix.cons_val_three]
  have hroot := Real.sq_sqrt (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hr : pearson sim obs = 1 / 2 := by
    rw [pearson, hcov, standardDeviation, standardDeviation, hsv, hov, ← pow_two, hroot]
    norm_num
  have ha : standardDeviation sim / standardDeviation obs = 1 := by
    rw [standardDeviation, standardDeviation, hsv, hov, div_self]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'
  have hb : mean sim / mean obs = 1 := by norm_num [hsm, hom]
  refine ⟨sim, obs, fun i => ?_, by rw [hsv]; norm_num, by rw [hov]; norm_num,
    by rw [hom]; norm_num, hr, ha, hb, ?_⟩
  · fin_cases i <;> norm_num [sim, obs]
  · rw [hr, ha, hb]
    exact weighted_kge_exceeds_correlation.2

end GeoLean.Hydrology.Gupta2009Efficiency
