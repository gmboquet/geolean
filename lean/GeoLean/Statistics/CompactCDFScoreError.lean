import GeoLean.Statistics.QuantileEnsembleCRPS
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# CRPS approximation on a bounded CDF support

For compactly supported laws, a uniform CDF error controls the score
at every verifying value. Midpoint quantile resampling therefore
approaches the score of the supplied compactly supported law uniformly.
-/

namespace GeoLean.Statistics.CompactCDFScoreError

open MeasureTheory Set Filter
open ContinuousRankedProbabilityScore QuantileEnsembleCRPS
open scoped BigOperators Topology

noncomputable section

theorem score_error_of_uniform_cdf_bound (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] (hF : Integrable id F) (hG : Integrable id G)
    (a b : ℝ) (hab : a ≤ b) (ε : ℝ) (hε : 0 ≤ ε) (y : ℝ)
    (hclose : ∀ t, |cdf F t - cdf G t| ≤ ε)
    (houtside : ∀ t ∉ Icc a b, cdf F t = cdf G t) :
    |score F y - score G y| ≤ 2 * ε * (b - a) := by
  have hY : Integrable id (Measure.dirac y) := integrable_dirac (by simp)
  have hSF : Integrable (fun t => (cdf F t - threshold y t)^2) volume := by
    simpa only [cdf_dirac] using (cdf_gap_integrable_and_integral F (Measure.dirac y) hF hY).1
  have hSG : Integrable (fun t => (cdf G t - threshold y t)^2) volume := by
    simpa only [cdf_dirac] using (cdf_gap_integrable_and_integral G (Measure.dirac y) hG hY).1
  let f := fun t => (cdf F t - threshold y t)^2 - (cdf G t - threshold y t)^2
  let upper := (Icc a b).indicator (fun _ => 2 * ε)
  have hupper : Integrable upper volume :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp [Real.volume_Icc]))
  have h (t : ℝ) : ‖f t‖ ≤ upper t := by
    rw [Real.norm_eq_abs]
    by_cases ht : t ∈ Icc a b
    · have hθ₀ : 0 ≤ threshold y t := by unfold threshold; split <;> norm_num
      have hθ₁ : threshold y t ≤ 1 := by unfold threshold; split <;> norm_num
      have hF₀ : 0 ≤ cdf F t := by unfold cdf; positivity
      have hG₀ : 0 ≤ cdf G t := by unfold cdf; positivity
      have hF₁ : cdf F t ≤ 1 := measureReal_le_one
      have hG₁ : cdf G t ≤ 1 := measureReal_le_one
      have hfactor : |cdf F t + cdf G t - 2 * threshold y t| ≤ 2 := by
        apply abs_le.mpr
        constructor <;> linarith
      have he : f t = (cdf F t - cdf G t) * (cdf F t + cdf G t - 2 * threshold y t) := by
        unfold f
        ring
      rw [he, abs_mul, show upper t = 2 * ε from indicator_of_mem ht _]
      exact (mul_le_mul (hclose t) hfactor (abs_nonneg _) hε).trans_eq (mul_comm _ _)
    · simp [f, upper, ht, houtside t ht]
  have hd : (∫ t, f t) = score F y - score G y := integral_sub hSF hSG
  calc
    _ = ‖∫ t, f t‖ := by rw [hd, Real.norm_eq_abs]
    _ ≤ ∫ t, ‖f t‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, upper t := integral_mono (hSF.sub hSG).norm hupper h
    _ = _ := by
      change (∫ t, (Icc a b).indicator (fun _ => 2 * ε) t) = _
      rw [integral_indicator_const _ measurableSet_Icc, smul_eq_mul, Measure.real,
        Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
      ring

theorem expected_score_error_of_uniform_bound (F G H : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] [IsProbabilityMeasure H]
    (hF : Integrable id F) (hG : Integrable id G) (hH : Integrable id H)
    (ε : ℝ) (h : ∀ y, |score F y - score G y| ≤ ε) :
    |(∫ y, score F y ∂H) - (∫ y, score G y ∂H)| ≤ ε := by
  have hint := (score_integrable hF hH).sub (score_integrable hG hH)
  rw [← integral_sub (score_integrable hF hH) (score_integrable hG hH), ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ y, ‖score F y - score G y‖ ∂H := norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℝ, ε ∂H := integral_mono hint.norm (integrable_const _) (by simpa only [Real.norm_eq_abs] using h)
    _ = _ := by rw [integral_const, measureReal_univ_eq_one, one_smul]

theorem midpoint_ensemble_cdf_at_endpoints (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (t : ℝ) (ht : cdf F t = 0 ∨ cdf F t = 1) :
    cdf (SquaredFeatureScore.ensemble (midpointEnsemble n F)) t = cdf F t := by
  rw [midpoint_ensemble_cdf]
  rcases ht with h | h
  · have hnone (i : Fin n) : ¬midpoint i ≤ 0 := not_le_of_gt (midpoint_pos i)
    simp [h, midpointCount, hnone]
  · have hall (i : Fin n) : midpoint i ≤ 1 := (midpoint_lt_one i).le
    simp [h, midpointCount, hall, show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']

theorem midpoint_ensemble_score_error (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (hF : Integrable id F)
    (a b : ℝ) (hab : a ≤ b) (hbelow : ∀ t < a, cdf F t = 0) (habove : ∀ t > b, cdf F t = 1)
    (y : ℝ) :
    |score (SquaredFeatureScore.ensemble (midpointEnsemble n F)) y - score F y| ≤ (b - a) / n := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M := SquaredFeatureScore.ensemble (midpointEnsemble n F)
  letI : IsProbabilityMeasure M := ensemble_probability _
  have hM : Integrable id M := ensemble_integrable_id _
  have houtside : ∀ t ∉ Icc a b, cdf M t = cdf F t := by
    intro t ht
    apply midpoint_ensemble_cdf_at_endpoints n hn F t
    rcases le_or_gt a t with ha | ha
    · have hb : b < t := lt_of_not_ge fun h => ht ⟨ha, h⟩
      exact Or.inr (habove t hb)
    · exact Or.inl (hbelow t ha)
  have h := score_error_of_uniform_cdf_bound M F hM hF a b hab (1 / (2 * (n : ℝ)))
    (by positivity) y (midpoint_ensemble_uniform_error n hn F) houtside
  refine h.trans_eq ?_
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem midpoint_ensemble_expected_score_error (n : ℕ) (hn : 0 < n) (F H : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Integrable id F) (hH : Integrable id H)
    (a b : ℝ) (hab : a ≤ b) (hbelow : ∀ t < a, cdf F t = 0) (habove : ∀ t > b, cdf F t = 1) :
    |(∫ y, score (SquaredFeatureScore.ensemble (midpointEnsemble n F)) y ∂H) -
        ∫ y, score F y ∂H| ≤ (b - a) / n := by
  letI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let M := SquaredFeatureScore.ensemble (midpointEnsemble n F)
  letI : IsProbabilityMeasure M := ensemble_probability _
  exact expected_score_error_of_uniform_bound M F H (ensemble_integrable_id _) hF hH _
    (midpoint_ensemble_score_error n hn F hF a b hab hbelow habove)

theorem midpoint_ensemble_expected_score_limit (F H : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure H] (hF : Integrable id F) (hH : Integrable id H)
    (a b : ℝ) (hab : a ≤ b) (hbelow : ∀ t < a, cdf F t = 0) (habove : ∀ t > b, cdf F t = 1) :
    Tendsto (fun n : ℕ => ∫ y, score (SquaredFeatureScore.ensemble (midpointEnsemble n F)) y ∂H)
      atTop (𝓝 (∫ y, score F y ∂H)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (b - a))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  simpa only [Real.norm_eq_abs] using midpoint_ensemble_expected_score_error
    n hn F H hF hH a b hab hbelow habove

end

end GeoLean.Statistics.CompactCDFScoreError
