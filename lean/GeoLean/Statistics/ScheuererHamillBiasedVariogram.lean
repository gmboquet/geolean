import GeoLean.Statistics.GaussianShiftedDifferenceMoments
import GeoLean.Statistics.ScheuererHamillGaussianVariogram
import GeoLean.Statistics.VariogramPairWeights

/-!
# Scheuerer and Hamill (2015), biased Gaussian forecasts and pair weights

Equation (5) and Section 3a fix the Gaussian covariance and linear mean
trend on five components. The exact variogram-score expectation uses
the first two powered difference moments at any positive order.
The factor connecting the two pair-counting conventions is pointwise.
-/

namespace GeoLean.Statistics.ScheuererHamillBiasedVariogram

open MeasureTheory ProbabilityTheory GaussianDifferenceMoments GaussianShiftedDifferenceMoments
open scoped BigOperators NNReal

noncomputable section

def trend (i : Fin 5) : ℝ := (i.val : ℝ) / 4 - 1 / 2

theorem trend_eq_printed : trend = ![-1 / 2, -1 / 4, 0, 1 / 4, 1 / 2] := by
  funext i
  fin_cases i <;> norm_num [trend]

def eqFiveDifferenceVariance {n : ℕ} (r v : ℝ) (i j : Fin n) : ℝ :=
  2 * v * (1 - Real.exp (-|(i.val : ℝ) - j.val| / r))

def inverseLag {n : ℕ} (ij : Fin n × Fin n) : ℝ :=
  ((ij.1.val.dist ij.2.val : ℕ) : ℝ)⁻¹

theorem inverseLag_symmetric {n : ℕ} (i j : Fin n) :
    inverseLag (i, j) = inverseLag (j, i) := by
  rw [inverseLag, inverseLag, Nat.dist_comm]

theorem inverseLag_normalized_score {n : ℕ} (p : ℝ) (hp : 0 < p)
    (P : Measure (Fin n → ℝ)) (y : Fin n → ℝ) :
    VariogramScore.score p (fun ij => inverseLag ij / 2) P y =
      ∑ ij ∈ Finset.univ.filter (fun ij : Fin n × Fin n => ij.1 < ij.2),
        inverseLag ij * (VariogramScore.differencePower p ij y - 2 * VariogramScore.variogram p P ij)^2 :=
  VariogramPairWeights.score_half_weights_eq_unordered p hp _ inverseLag_symmetric P y

theorem equation_five_difference_variance {n : ℕ} (r v : ℝ)
    (P : Measure (Fin n → ℝ)) [IsGaussian P]
    (hC : ∀ i j, covariance (fun y => y i) (fun y => y j) P =
      (v • LagCorrelationKernels.exponential r n) i j) (i j : Fin n) :
    differenceVariance P i j = eqFiveDifferenceVariance r v i j := by
  rw [difference_variance_of_covariance P _ hC]
  simp only [eqFiveDifferenceVariance, LagCorrelationKernels.exponential, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, sub_self, abs_zero, neg_zero, zero_div, Real.exp_zero, mul_one]
  ring

theorem section_three_a_biased_pair_moments (p : ℝ) (hp : 0 < p) :
    ∃ F : Measure (Fin 5 → ℝ), IsGaussian F ∧
      (∀ i, (∫ y, y i ∂F) = trend i) ∧
      (∀ i j, covariance (fun y => y i) (fun y => y j) F =
        ((1 : ℝ) • LagCorrelationKernels.exponential 3 5) i j) ∧
      ∀ i j : Fin 5,
        (∫ y, VariogramScore.differencePower p (i, j) y ∂F) =
          GaussianShiftedAbsoluteMoments.moment p
          (((i.val : ℝ) - j.val) / 4) (eqFiveDifferenceVariance 3 1 i j).toNNReal := by
  obtain ⟨F, hF, hm, hC⟩ := ScheuererHamillGaussianVariogram.exponential_model_law
    5 trend (r := 3) (v := 1) (by norm_num) (by norm_num)
  letI := hF
  refine ⟨F, hF, hm, hC, fun i j => ?_⟩
  rw [power_mean p hp]
  unfold pairMoment
  rw [hm, hm, equation_five_difference_variance 3 1 F hC]
  congr 1
  unfold trend
  ring

theorem gaussian_expected_ensemble_score {Site Member Ω : Type*}
    [Fintype Site] [Fintype Member] [Nonempty Member] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : ℝ) (hp : 0 < p)
    (weight : Site × Site → ℝ) (F G : Measure (Site → ℝ)) [IsGaussian F] [IsGaussian G]
    (draw : Member → Ω → Site → ℝ) (hmap : ∀ m, P.map (draw m) = F)
    (hm : ∀ m, Measurable (draw m)) (hi : Pairwise fun m n => IndepFun (draw m) (draw n) P) :
    (∫ y, ∫ ω, VariogramScore.score p weight (SquaredFeatureScore.ensemble (fun m => draw m ω)) y ∂P ∂G) =
      (∑ ij, weight ij * (pairMoment (2 * p) G ij - (pairMoment p G ij)^2 +
        (pairMoment p G ij - pairMoment p F ij)^2)) +
      (∑ ij, weight ij * (pairMoment (2 * p) F ij - (pairMoment p F ij)^2)) / (Fintype.card Member : ℝ) := by
  simp_rw [ScheuererHamillEnsemble.expected_empirical_score p hp weight F (gaussian_lawFamily F p)
    draw _ hmap hm hi, power_variance p hp]
  have hG : Integrable (VariogramScore.score p weight F) G := by
    apply integrable_finset_sum
    intro ij _
    exact (SquaredFeatureScore.integrable_squared _ F G
      (VariogramScore.pair_memLp p hp (gaussian_lawFamily G p) ij)).const_mul _
  rw [integral_add hG (integrable_const _), expected_population_score p hp, integral_const,
    measureReal_univ_eq_one, one_smul]

theorem section_three_a_squared_score_cancellation {Site : Type*} [Fintype Site]
    (weight : Site × Site → ℝ) (F G : Measure (Site → ℝ)) [IsGaussian F] [IsGaussian G]
    (hG : ∀ i j, (∫ y, y i ∂G) = ∫ y, y j ∂G)
    (hbalance : ∀ ij : Site × Site, weight ij ≠ 0 →
      ((∫ y, y ij.1 ∂F) - ∫ y, y ij.2 ∂F)^2 + differenceVariance F ij.1 ij.2 =
        differenceVariance G ij.1 ij.2) :
    VariogramScore.score 2 weight F = VariogramScore.score 2 weight G := by
  funext y
  simp only [VariogramScore.score, SquaredFeatureScore.score, ProperScoreComposition.aggregate,
    SquaredFeatureScore.squared]
  apply Finset.sum_congr rfl
  intro ij _
  by_cases hw : weight ij = 0
  · simp [hw]
  · rw [squared_difference_moment, squared_difference_moment, hG ij.1 ij.2, sub_self]
    rw [hbalance ij hw]
    ring

end

end GeoLean.Statistics.ScheuererHamillBiasedVariogram
