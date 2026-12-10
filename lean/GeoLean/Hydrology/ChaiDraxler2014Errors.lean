import GeoLean.Statistics.FiniteErrorMagnitude
import GeoLean.Statistics.GaussianAbsoluteMoments
import GeoLean.Statistics.IIDFeatureMean

/-!
# Chai and Draxler (2014), RMSE and MAE

The paired-vector identities and triangle inequality hold for arbitrary
finite real residuals. Gaussian scale and sampling claims use the specified
population law and independent draws where the sample model is invoked.
-/

namespace GeoLean.Hydrology.ChaiDraxler2014Errors

open GeoLean.Statistics
open GeoLean.Statistics.FiniteRMSE (rms)
open GeoLean.Statistics.FiniteErrorMagnitude (meanMagnitude)
open GeoLean.Statistics.FiniteEnsembleRisk (sampleMean)
open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

noncomputable section

variable {Index : Type*} [Fintype Index] [Nonempty Index]

/-- The sums and norm scalings printed in Eqs. (1)–(4). -/
theorem score_formulas (e : Index → ℝ) :
    let n := (Fintype.card Index : ℝ)
    meanMagnitude e = (∑ i, |e i|) / n ∧
    rms e = Real.sqrt ((∑ i, (e i) ^ 2) / n) ∧
    (∑ i, |e i|) = n * meanMagnitude e ∧
    Real.sqrt (∑ i, (e i) ^ 2) = Real.sqrt n * rms e := by
  have hn : 0 < (Fintype.card Index : ℝ) := by exact_mod_cast Fintype.card_pos
  have h₁ : meanMagnitude e = (∑ i, |e i|) / (Fintype.card Index : ℝ) :=
    Fintype.expect_eq_sum_div_card _
  have h₂ : rms e = Real.sqrt ((∑ i, (e i) ^ 2) / (Fintype.card Index : ℝ)) := by
    rw [rms, Fintype.expect_eq_sum_div_card]
  refine ⟨h₁, h₂, ?_, ?_⟩
  · rw [h₁, mul_div_cancel₀ _ hn.ne']
  · rw [h₂, ← Real.sqrt_mul hn.le, mul_div_cancel₀ _ hn.ne']

theorem norm_triangle {V : Type*} [SeminormedAddCommGroup V] (x y z : V) :
    ‖x - y‖ = ‖(x - z) - (y - z)‖ ∧ ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := by
  have h : (x - z) - (y - z) = x - y := by abel
  exact ⟨by rw [h], h ▸ norm_sub_le (x - z) (y - z)⟩

omit [Nonempty Index] in
/-- Eq. (7), the triangle inequality for the normalized Euclidean distance. -/
theorem rms_triangle (x y z : Index → ℝ) :
    rms (fun i => x i - y i) ≤ rms (fun i => x i - z i) + rms (fun i => y i - z i) := by
  have h : (fun i => (x i - z i) - (y i - z i)) = (fun i => x i - y i) := by
    funext i
    ring
  rw [← h]
  exact FiniteRMSE.rms_sub_le _ _

/-- Eq. (6), before normalizing by the size of the shared index. -/
theorem euclidean_triangle (x y z : Index → ℝ) :
    Real.sqrt (∑ i, (x i - y i) ^ 2) ≤
      Real.sqrt (∑ i, (x i - z i) ^ 2) + Real.sqrt (∑ i, (y i - z i) ^ 2) := by
  rw [(score_formulas (fun i => x i - y i)).2.2.2,
    (score_formulas (fun i => x i - z i)).2.2.2,
    (score_formulas (fun i => y i - z i)).2.2.2, ← mul_add]
  exact mul_le_mul_of_nonneg_left (rms_triangle x y z) (Real.sqrt_nonneg _)

theorem rms_metric (x y z : Index → ℝ) :
    0 ≤ rms (fun i => x i - y i) ∧
    (rms (fun i => x i - y i) = 0 ↔ x = y) ∧
    rms (fun i => x i - y i) = rms (fun i => y i - x i) ∧
    rms (fun i => x i - y i) ≤ rms (fun i => x i - z i) + rms (fun i => y i - z i) := by
  have nonneg : 0 ≤ rms (fun i => x i - y i) := Real.sqrt_nonneg _
  refine ⟨nonneg, ?_, ?_, rms_triangle x y z⟩
  · rw [(score_formulas (fun i => x i - y i)).2.1, Real.sqrt_eq_zero
        (div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (x i - y i)) (by positivity)),
      div_eq_zero_iff, or_iff_left (show (Fintype.card Index : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero),
      Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i - y i))]
    simp only [Finset.mem_univ, true_implies, sq_eq_zero_iff, sub_eq_zero]
    exact funext_iff.symm
  · conv_lhs => rw [show (fun i => x i - y i) = (fun i => -(y i - x i)) by funext i; ring]
    exact FiniteRMSE.rms_neg _

private def printedMAE : Fin 5 → ℝ := ![0.70, 0.57, 1.33, 1.16, 0.76]
private def printedRMS : Fin 5 → ℝ := ![0.92, 0.65, 1.48, 1.02, 0.79]

/-- Table 1's size-four row is impossible even after arbitrary re-pairing
and allowing a half-unit of the last printed decimal on each score. -/
theorem table_one_size_four_infeasible (residuals : Fin 5 → Fin 4 → ℝ) (pairing : Equiv.Perm (Fin 5))
    (hMAE : ∀ i, |meanMagnitude (residuals i) - printedMAE i| ≤ 1 / 200)
    (hRMS : ∀ i, |rms (residuals i) - printedRMS (pairing i)| ≤ 1 / 200) : False := by
  have bounded (i : Fin 5) : printedMAE i - 1 / 200 ≤ printedRMS (pairing i) + 1 / 200 := by
    have ha := (abs_le.mp (hMAE i)).1
    have hr := (abs_le.mp (hRMS i)).2
    linarith [FiniteErrorMagnitude.meanMagnitude_le_rms (residuals i)]
  have onlyLarge (j : Fin 5) (h : (1.1 : ℝ) < printedRMS j) : j = 2 := by
    fin_cases j <;> first | rfl | norm_num [printedRMS] at h
  have high₂ : (1.1 : ℝ) < printedRMS (pairing 2) := by
    have h := bounded 2
    change (1.33 : ℝ) - 1 / 200 ≤ printedRMS (pairing 2) + 1 / 200 at h
    linarith
  have high₃ : (1.1 : ℝ) < printedRMS (pairing 3) := by
    have h := bounded 3
    change (1.16 : ℝ) - 1 / 200 ≤ printedRMS (pairing 3) + 1 / 200 at h
    linarith
  exact (by decide : (2 : Fin 5) ≠ 3) (pairing.injective ((onlyLarge _ high₂).trans (onlyLarge _ high₃).symm))

/-- Footnote 1's formula uses the corrected sample divisor. Even a sample
with exactly zero empirical mean can have a different RMS. -/
theorem footnote_centered_counterexample :
    ∃ e : Fin 2 → ℝ, ForecastEfficiency.mean e = 0 ∧
      rms e = 1 ∧ FiniteVariability.sampleStandardDeviation e = Real.sqrt 2 := by
  refine ⟨![1, -1], ?_, ?_, ?_⟩
  all_goals norm_num [ForecastEfficiency.mean, rms, FiniteVariability.sampleStandardDeviation,
    FiniteVariability.sampleVariance, Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

omit [Nonempty Index] in
theorem footnote_centered_divisor (e : Index → ℝ) (hn : 1 < Fintype.card Index)
    (hmean : ForecastEfficiency.mean e = 0) :
    FiniteVariability.sampleStandardDeviation e =
      Real.sqrt ((Fintype.card Index : ℝ) / ((Fintype.card Index : ℝ) - 1)) * rms e := by
  rw [FiniteVariability.sample_deviation_eq_scale_mul_population e hn]
  simp [ForecastEfficiency.standardDeviation, ForecastEfficiency.variance, rms, hmean]

/-- The population targets of the two scores under the centered Gaussian
law with variance parameter v. -/
theorem gaussian_population_scores (v : ℝ≥0) :
    (∫ x : ℝ, |x| ∂gaussianReal 0 v) = Real.sqrt (2 * (v : ℝ) / Real.pi) ∧
    (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 v) = (v : ℝ) := by
  constructor
  · simpa only [Real.rpow_one, GaussianAbsoluteMoments.moment_one] using
      GaussianAbsoluteMoments.absolute_power_integral 1 one_pos v
  · simpa only [Real.rpow_two, sq_abs, GaussianAbsoluteMoments.moment_two] using
      GaussianAbsoluteMoments.absolute_power_integral 2 zero_lt_two v

theorem gaussian_scale_from_population_mae (v : ℝ≥0) :
    Real.sqrt (Real.pi / 2) * (∫ x : ℝ, |x| ∂gaussianReal 0 v) = Real.sqrt (v : ℝ) := by
  rw [(gaussian_population_scores v).1, ← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2)]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- The actual standard error of the signed mean under independent draws. -/
theorem gaussian_mean_standard_error (v : ℝ≥0) :
    let law := IIDFeatureMean.draws (Member := Index) (gaussianReal 0 v)
    let m := sampleMean (fun i (s : Index → ℝ) => s i)
    (∫ s, m s ∂law) = 0 ∧
      Real.sqrt (ProbabilityTheory.variance m law) =
        Real.sqrt (v : ℝ) / Real.sqrt (Fintype.card Index : ℝ) := by
  obtain ⟨_, expected, spread⟩ := IIDFeatureMean.feature_mean_moments (Member := Index)
    (gaussianReal 0 v) id measurable_id (memLp_id_gaussianReal 2)
  simp only [id_eq] at expected
  rw [integral_id_gaussianReal] at expected
  rw [variance_id_gaussianReal] at spread
  dsimp only [id] at expected spread ⊢
  exact ⟨expected, by rw [spread, Real.sqrt_div (by positivity : 0 ≤ (v : ℝ))]⟩

theorem gaussian_mae_deviation (v : ℝ≥0) {radius : ℝ} (hr : 0 < radius) :
    (IIDFeatureMean.draws (gaussianReal 0 v)).real {s : Index → ℝ |
      radius ≤ |meanMagnitude s - Real.sqrt (2 * (v : ℝ) / Real.pi)|} ≤
      (1 - 2 / Real.pi) * (v : ℝ) / ((Fintype.card Index : ℝ) * radius ^ 2) := by
  have square : MemLp (fun x : ℝ => |x|) 2 (gaussianReal 0 v) := by
    simpa only [id_eq, Real.norm_eq_abs] using (memLp_id_gaussianReal (μ := 0) (v := v) 2).norm
  have h := IIDFeatureMean.feature_mean_deviation (Member := Index)
    (gaussianReal 0 v) (fun x : ℝ => |x|) continuous_abs.measurable square hr
  have hv := GaussianAbsoluteMoments.absolute_power_one_variance v
  simp only [Real.rpow_one] at hv
  simpa only [(gaussian_population_scores v).1, hv, sampleMean, (score_formulas _).1] using h

theorem gaussian_squared_rms_deviation (v : ℝ≥0) {radius : ℝ} (hr : 0 < radius) :
    (IIDFeatureMean.draws (gaussianReal 0 v)).real {s : Index → ℝ |
      radius ≤ |rms s ^ 2 - (v : ℝ)|} ≤
      2 * (v : ℝ) ^ 2 / ((Fintype.card Index : ℝ) * radius ^ 2) := by
  have fourth := GaussianAbsoluteMoments.integrable_absolute_power 4 (by norm_num) 0 v
  have h₄ (x : ℝ) : |x| ^ (4 : ℝ) = (x ^ 2) ^ 2 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs]
  simp only [h₄] at fourth
  have square : MemLp (fun x : ℝ => x ^ 2) 2 (gaussianReal 0 v) :=
    (memLp_two_iff_integrable_sq (continuous_id.pow 2).aestronglyMeasurable).2 fourth
  have h := IIDFeatureMean.feature_mean_deviation (Member := Index)
    (gaussianReal 0 v) (fun x : ℝ => x ^ 2) (continuous_id.pow 2).measurable square hr
  have hv := GaussianAbsoluteMoments.absolute_power_two_variance v
  simp only [Real.rpow_two, sq_abs] at hv
  have hs (s : Index → ℝ) :
      rms s ^ 2 = sampleMean (fun i (t : Index → ℝ) => (t i) ^ 2) s := by
    rw [rms, Real.sq_sqrt (FiniteRMSE.mean_square_nonneg s), Fintype.expect_eq_sum_div_card]
    rfl
  simpa only [(gaussian_population_scores v).2, hv, hs] using h

/-- Under the standard-normal model of Table 1, the population scale is 1.
This repeated-sampling guarantee is a bound for the stated iid regime. -/
theorem standard_gaussian_rms_deviation {radius : ℝ} (hr : 0 < radius) :
    (IIDFeatureMean.draws (gaussianReal 0 1)).real {s : Index → ℝ |
      radius ≤ |rms s - 1|} ≤ 2 / ((Fintype.card Index : ℝ) * radius ^ 2) := by
  have h := gaussian_squared_rms_deviation (Index := Index) 1 hr
  have included : {s : Index → ℝ | radius ≤ |rms s - 1|} ⊆
      {s : Index → ℝ | radius ≤ |rms s ^ 2 - 1|} := by
    intro s hs
    change radius ≤ |rms s - 1| at hs
    change radius ≤ |(rms s) ^ 2 - 1|
    have hn : 0 ≤ rms s := Real.sqrt_nonneg _
    rw [show rms s ^ 2 - 1 = (rms s - 1) * (rms s + 1) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ rms s + 1)]
    exact hs.trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith))
  exact (measureReal_mono included).trans (by simpa only [NNReal.coe_one, one_pow, mul_one] using h)

end

end GeoLean.Hydrology.ChaiDraxler2014Errors
