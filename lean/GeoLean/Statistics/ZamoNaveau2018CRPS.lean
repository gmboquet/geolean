import GeoLean.Statistics.ContinuousRankedProbabilityScore
import GeoLean.Statistics.OrderedEnsembleMoments
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Zamo and Naveau (2018), CRPS estimators in Section 2 and Appendix B

The sample integral equals the empirical energy score. For ordered input
the probability-weighted moment estimator equals the fair score, and
their gap is a scaled sample L-moment. Only the expected bias calculation
requires a sampling law.
-/

namespace GeoLean.Statistics.ZamoNaveau2018CRPS

open MeasureTheory ProbabilityTheory ContinuousRankedProbabilityScore
open scoped BigOperators

noncomputable section

def empiricalIntegral {Member : Type*} [Fintype Member] (x : Member → ℝ) (y : ℝ) : ℝ :=
  ∫ t : ℝ, ((∑ i, threshold (x i) t) / Fintype.card Member - threshold y t)^2

def sampleLMoment {Member : Type*} [Fintype Member] [DecidableEq Member] (x : Member → ℝ) : ℝ :=
  EnergyScore.distinctPairSum distance x /
    (2 * (Fintype.card Member : ℝ) * (Fintype.card Member - 1))

def betaZero {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i, x i) / n

def betaOne {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, (i.val : ℝ) * x i) / ((n : ℝ) * ((n : ℝ) - 1))

def pwmScore {n : ℕ} (x : Fin n → ℝ) (y : ℝ) : ℝ :=
  EnergyScore.observationSum distance x y / n + betaZero x - 2 * betaOne x

theorem appendix_b_integral_eq_energy {Member : Type*} [Fintype Member] [DecidableEq Member]
    [Nonempty Member] (x : Member → ℝ) (y : ℝ) :
    empiricalIntegral x y = EnergyScore.empiricalScore distance x y := by
  letI := ensemble_probability x
  have heq : empiricalIntegral x y = score (SquaredFeatureScore.ensemble x) y := by
    simp only [empiricalIntegral, score, ensemble_cdf]
  rw [heq, score_eq_energy _ (ensemble_integrable_id x), EnergyScore.empirical_score_eq]
  intro a
  simp [distance]

theorem appendix_b_rank_lmoment {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (hx : Monotone x) :
    sampleLMoment x =
      (∑ i : Fin n, (2 * (i.val : ℝ) + 1 - n) * x i) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hn₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  have hpair : EnergyScore.distinctPairSum distance x = 2 *
      ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - n) * x i := by
    rw [EnergyScore.empirical_pair_sum (fun a => by simp [distance])]
    exact OrderedEnsembleMoments.sorted_absolute_pair_sum x hx
  rw [sampleLMoment, hpair, Fintype.card_fin]
  field_simp

theorem appendix_b_lmoment_eq_pwm {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (hx : Monotone x) :
    sampleLMoment x = 2 * betaOne x - betaZero x := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hn₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  rw [appendix_b_rank_lmoment hn x hx, betaOne, betaZero]
  simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by field_simp; ring

theorem appendix_b_fair_eq_pwm {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (hx : Monotone x) (y : ℝ) :
    EnergyScore.unbiasedScore distance x y = pwmScore x y := by
  rw [EnergyScore.unbiasedScore, ← sampleLMoment, appendix_b_lmoment_eq_pwm hn x hx,
    pwmScore, Fintype.card_fin]
  ring

theorem equation_two {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (hx : Monotone x) (y : ℝ) :
    empiricalIntegral x y = pwmScore x y + sampleLMoment x / n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : (n : ℝ) ≠ 0 := by linarith
  have hn₁ : (n : ℝ) - 1 ≠ 0 := by linarith
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  rw [appendix_b_integral_eq_energy, ← appendix_b_fair_eq_pwm hn x hx, EnergyScore.empiricalScore,
    EnergyScore.unbiasedScore, sampleLMoment, Fintype.card_fin]
  field_simp
  ring

theorem appendix_b_double_index_factor {n : ℕ} (x : Fin n → ℝ) :
    (∑ i : Fin n, ∑ _j : Fin n, (2 * (i.val : ℝ) + 1 - n) * x i) =
      (n : ℝ) * ∑ i : Fin n, (2 * (i.val : ℝ) + 1 - n) * x i := by
  simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]

theorem random_member_expected_estimators {Ω Member : Type*} [MeasurableSpace Ω] [Fintype Member]
    [DecidableEq Member] [Nonempty Member] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF : Integrable id F) (y : ℝ)
    (draw : Member → Ω → ℝ) (hm : ∀ i, Measurable (draw i))
    (hlaw : ∀ i, P.map (draw i) = F)
    (hi : Pairwise fun i j => IndepFun (draw i) (draw j) P) (hn : 1 < Fintype.card Member) :
    (∫ ω, empiricalIntegral (fun i => draw i ω) y ∂P) =
      score F y + EnergyScore.pairExpectation distance F F / (2 * Fintype.card Member) ∧
    (∫ ω, EnergyScore.unbiasedScore distance (fun i => draw i ω) y ∂P) = score F y := by
  rw [score_eq_energy F hF]
  simp_rw [appendix_b_integral_eq_energy]
  exact EnergyScore.expected_ensemble_scores distance F y draw hm hlaw hi measurable_distance
    (integrable_distance_observation hF y) (integrable_distance hF hF) hn

theorem equation_one {Ω Member : Type*} [MeasurableSpace Ω] [Fintype Member]
    [DecidableEq Member] [Nonempty Member] {P : Measure Ω} [IsProbabilityMeasure P]
    (F G : Measure ℝ) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable id F) (hG : Integrable id G)
    (draw : Member → Ω → ℝ) (hm : ∀ i, Measurable (draw i))
    (hlaw : ∀ i, P.map (draw i) = F)
    (hi : Pairwise fun i j => IndepFun (draw i) (draw j) P) (hn : 1 < Fintype.card Member) :
    (∫ y, ∫ ω, empiricalIntegral (fun i => draw i ω) y ∂P ∂G) =
      (∫ y, score F y ∂G) + EnergyScore.pairExpectation distance F F / (2 * Fintype.card Member) := by
  simp_rw [fun y => (random_member_expected_estimators F hF y draw hm hlaw hi hn).1]
  rw [integral_add (score_integrable hF hG) (integrable_const _),
    integral_const, measureReal_univ_eq_one, one_smul]


theorem sorted_pwm_eq_fair {n : ℕ} (hn : 1 < n) (x : Fin n → ℝ) (y : ℝ) :
    pwmScore (x ∘ Tuple.sort x) y = EnergyScore.unbiasedScore distance x y := by
  rw [← appendix_b_fair_eq_pwm hn _ (Tuple.monotone_sort x)]
  unfold EnergyScore.unbiasedScore EnergyScore.observationSum
  have hdiag (a : ℝ) : distance (a, a) = 0 := by simp [distance]
  rw [EnergyScore.empirical_pair_sum hdiag, EnergyScore.empirical_pair_sum hdiag]
  simp only [Function.comp_apply]
  have hobs : (∑ i, distance (x (Tuple.sort x i), y)) = ∑ i, distance (x i, y) :=
    Equiv.sum_comp (Tuple.sort x) (fun i => distance (x i, y))
  have hpair : (∑ i, ∑ j, distance (x (Tuple.sort x i), x (Tuple.sort x j))) =
      ∑ i, ∑ j, distance (x i, x j) := by
    have hinner (i : Fin n) : (∑ j, distance (x (Tuple.sort x i), x (Tuple.sort x j))) =
        ∑ j, distance (x (Tuple.sort x i), x j) :=
      Equiv.sum_comp (Tuple.sort x) (fun j => distance (x (Tuple.sort x i), x j))
    simp_rw [hinner]
    exact Equiv.sum_comp (Tuple.sort x) (fun i => ∑ j, distance (x i, x j))
  rw [hobs, hpair]

theorem random_ranked_pwm_unbiased {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 1 < n)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF : Integrable id F) (y : ℝ)
    (draw : Fin n → Ω → ℝ) (hm : ∀ i, Measurable (draw i))
    (hlaw : ∀ i, P.map (draw i) = F)
    (hi : Pairwise fun i j => IndepFun (draw i) (draw j) P) :
    (∫ ω, pwmScore ((fun i => draw i ω) ∘ Tuple.sort (fun i => draw i ω)) y ∂P) = score F y := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simp_rw [sorted_pwm_eq_fair hn]
  exact (random_member_expected_estimators F hF y draw hm hlaw hi (by simpa using hn)).2

theorem fixed_ensemble_strict_population_gap {Member : Type*} [Fintype Member] [Nonempty Member]
    (x : Member → ℝ) (F : Measure ℝ) [IsProbabilityMeasure F] (hF : Integrable id F)
    (hne : SquaredFeatureScore.ensemble x ≠ F) :
    (∫ y, score F y ∂F) < ∫ y, empiricalIntegral x y ∂F := by
  letI := ensemble_probability x
  have h (y : ℝ) : empiricalIntegral x y = score (SquaredFeatureScore.ensemble x) y := by
    simp only [empiricalIntegral, score, ensemble_cdf]
  simp_rw [h]
  exact strict_expected_score_gap _ F (ensemble_integrable_id x) hF hne

theorem appendix_a_weighted_median {Member : Type*} [Fintype Member]
    (w x : Member → ℝ) (hw : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (F : Measure ℝ) [IsProbabilityMeasure F] (hF : Integrable id F)
    (m : ℝ) (h₀ : F.real (Set.Iio m) ≤ 1 / 2) (h₁ : 1 / 2 ≤ ContinuousRankedProbabilityScore.cdf F m) :
    (∫ y, (∫ t : ℝ, |(∑ i, w i * threshold m t) - threshold y t|) ∂F) ≤
      ∫ y, (∫ t : ℝ, |(∑ i, w i * threshold (x i) t) - threshold y t|) ∂F := by
  have he₁ : (∫ y, (∫ t : ℝ, |(∑ i, w i * threshold m t) - threshold y t|) ∂F) =
      ∫ y, ∑ i, w i * distance (m, y) ∂F :=
    integral_congr_ae (ae_of_all _ fun y => weighted_threshold_absolute_integral w (fun _ => m) hw hw₁ y)
  have he₂ : (∫ y, (∫ t : ℝ, |(∑ i, w i * threshold (x i) t) - threshold y t|) ∂F) =
      ∫ y, ∑ i, w i * distance (x i, y) ∂F :=
    integral_congr_ae (ae_of_all _ fun y => weighted_threshold_absolute_integral w x hw hw₁ y)
  rw [he₁, he₂]
  have h (z : ℝ) : Integrable (fun y => distance (z, y)) F := by
    simpa only [distance, abs_sub_comm] using integrable_distance_observation hF z
  rw [integral_finset_sum _ (fun i _ => (h m).const_mul (w i)),
    integral_finset_sum _ (fun i _ => (h (x i)).const_mul (w i))]
  simp_rw [integral_const_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hw i)
  simpa only [distance, abs_sub_comm] using median_minimizes_absolute_error F hF m h₀ h₁ (x i)

end

end GeoLean.Statistics.ZamoNaveau2018CRPS
