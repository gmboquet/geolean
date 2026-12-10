import GeoLean.Statistics.GaussianShiftedMomentTruncation
import GeoLean.Statistics.ScheuererHamillBiasedVariogram
import GeoLean.Statistics.VariogramMomentError

/-!
# Exact-arithmetic truncation for the synthetic Gaussian variogram study

The printed Section 3a trend and Eq. (5) covariance bound the shift ratio.
The moment bounds cover orders one half, one, and two and their double
orders. Centered differences in the other Gaussian scenarios need only
the first term. These bounds concern series truncation in real arithmetic.
-/

namespace GeoLean.Statistics.ScheuererHamillVariogramTruncation

open MeasureTheory ProbabilityTheory GaussianDifferenceMoments GaussianShiftedDifferenceMoments
open ScheuererHamillBiasedVariogram GaussianShiftedMomentTruncation
open scoped NNReal BigOperators

noncomputable section

def biasedDifferenceMean (i j : Fin 5) : ℝ := ((i.val : ℝ) - j.val) / 4

def biasedDifferenceVariance (i j : Fin 5) : ℝ≥0 := (eqFiveDifferenceVariance 3 1 i j).toNNReal

def momentTolerance : ℝ := 1 / 10 ^ 21

theorem section_three_a_shift_regime (i j : Fin 5) :
    (biasedDifferenceVariance i j : ℝ) ≤ 2 ∧
      GaussianShiftedAbsoluteMoments.shiftExponent (biasedDifferenceMean i j)
        (biasedDifferenceVariance i j) ≤ 1 / 2 := by
  let a := |(i.val : ℝ) - j.val|
  let v := eqFiveDifferenceVariance 3 1 i j
  have ha : 0 ≤ a := abs_nonneg _
  have hi : (i.val : ℝ) ≤ 4 := by exact_mod_cast (show i.val ≤ 4 by omega)
  have hj : (j.val : ℝ) ≤ 4 := by exact_mod_cast (show j.val ≤ 4 by omega)
  have haj : a ≤ 4 := by
    unfold a
    exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) i.val],
      by linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩
  have hvform : v = 2 * (1 - Real.exp (-a / 3)) := by simp [v, a, eqFiveDifferenceVariance]
  have hneg : 0 ≤ a / 3 := by positivity
  have he : Real.exp (-a / 3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hvnonneg : 0 ≤ v := by rw [hvform]; linarith
  have hcast : (biasedDifferenceVariance i j : ℝ) = v := Real.coe_toNNReal _ hvnonneg
  refine ⟨by rw [hcast, hvform]; linarith [Real.exp_pos (-a / 3)], ?_⟩
  have he' : Real.exp (-a / 3) ≤ 1 / (1 + a / 3) := by
    rw [show -a / 3 = -(a / 3) by ring, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [Real.add_one_le_exp (a / 3)])
  have hbase : 2 * a / (a + 3) ≤ v := by
    rw [hvform]
    have hden : a + 3 ≠ 0 := (by positivity : 0 < a + 3).ne'
    have hform : 2 * a / (a + 3) = 2 * (1 - 1 / (1 + a / 3)) := by field_simp; ring
    rw [hform]
    linarith
  have hsmall : a ^ 2 / 16 ≤ 2 * a / (a + 3) := by
    have hden : 0 < a + 3 := by positivity
    apply (le_div_iff₀ hden).2
    have hmul := mul_le_mul haj (show a + 3 ≤ 7 by linarith) (by positivity : 0 ≤ a + 3)
      (by norm_num : (0 : ℝ) ≤ 4)
    have hmul' := mul_le_mul_of_nonneg_right hmul ha
    nlinarith
  have hmean : (biasedDifferenceMean i j)^2 = a ^ 2 / 16 := by
    unfold biasedDifferenceMean a
    rw [sq_abs]
    ring
  rw [GaussianShiftedAbsoluteMoments.shiftExponent, hcast, hmean]
  rcases hvnonneg.eq_or_lt with hzero | hpos
  · rw [← hzero, mul_zero, div_zero]
    norm_num
  · apply (div_le_iff₀ (by positivity : 0 < 2 * v)).2
    linarith [hsmall.trans hbase]

theorem section_three_a_eighty_one_moment_error (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4)
    (i j : Fin 5) :
    0 ≤ GaussianShiftedAbsoluteMoments.moment p (biasedDifferenceMean i j) (biasedDifferenceVariance i j) -
      partialMoment p (biasedDifferenceMean i j) (biasedDifferenceVariance i j) 81 ∧
    GaussianShiftedAbsoluteMoments.moment p (biasedDifferenceMean i j) (biasedDifferenceVariance i j) -
      partialMoment p (biasedDifferenceMean i j) (biasedDifferenceVariance i j) 81 ≤ momentTolerance := by
  obtain ⟨hv, hlambda⟩ := section_three_a_shift_regime i j
  obtain ⟨h₀, h₁⟩ := small_shift_absolute_remainder p hp hp₄ _ hv hlambda 81 (by decide)
  exact ⟨h₀, h₁.trans (by norm_num [momentTolerance])⟩

theorem section_three_a_pair_moment (p : ℝ) (F : Measure (Fin 5 → ℝ)) [IsGaussian F]
    (hμ : ∀ i, (∫ y, y i ∂F) = trend i)
    (hC : ∀ i j, covariance (fun y => y i) (fun y => y j) F =
      ((1 : ℝ) • LagCorrelationKernels.exponential 3 5) i j) (i j : Fin 5) :
    pairMoment p F (i, j) =
      GaussianShiftedAbsoluteMoments.moment p (biasedDifferenceMean i j) (biasedDifferenceVariance i j) := by
  unfold pairMoment biasedDifferenceMean biasedDifferenceVariance
  rw [hμ, hμ, equation_five_difference_variance 3 1 F hC]
  congr 1
  unfold trend
  ring

def approximatePairMean (p : ℝ) (ij : Fin 5 × Fin 5) : ℝ :=
  partialMoment p (biasedDifferenceMean ij.1 ij.2) (biasedDifferenceVariance ij.1 ij.2) 81

theorem section_three_a_pair_error (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4)
    (F : Measure (Fin 5 → ℝ)) [IsGaussian F] (hμ : ∀ i, (∫ y, y i ∂F) = trend i)
    (hC : ∀ i j, covariance (fun y => y i) (fun y => y j) F =
      ((1 : ℝ) • LagCorrelationKernels.exponential 3 5) i j) (ij : Fin 5 × Fin 5) :
    |approximatePairMean p ij - pairMoment p F ij| ≤ momentTolerance := by
  obtain ⟨i, j⟩ := ij
  obtain ⟨h₀, h₁⟩ := section_three_a_eighty_one_moment_error p hp hp₄ i j
  rw [section_three_a_pair_moment p F hμ hC, approximatePairMean, abs_sub_comm, abs_of_nonneg h₀]
  exact h₁

theorem section_three_a_score_error (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4)
    (F : Measure (Fin 5 → ℝ)) [IsGaussian F] (hμ : ∀ i, (∫ y, y i ∂F) = trend i)
    (hC : ∀ i j, covariance (fun y => y i) (fun y => y j) F =
      ((1 : ℝ) • LagCorrelationKernels.exponential 3 5) i j)
    (weight : Fin 5 × Fin 5 → ℝ) (y : Fin 5 → ℝ) :
    |(∑ ij, weight ij * (VariogramScore.differencePower p ij y - approximatePairMean p ij)^2) -
        VariogramScore.score p weight F y| ≤
      ∑ ij, |weight ij| * (2 * |VariogramScore.differencePower p ij y - ∫ z,
        VariogramScore.differencePower p ij z ∂F| * momentTolerance + momentTolerance^2) :=
  VariogramMomentError.score_error_of_moment_bounds p weight F y _ _ fun ij => by
    rw [power_mean p hp]
    exact section_three_a_pair_error p hp hp₄ F hμ hC ij

theorem section_three_a_power_variance_error (p : ℝ) (hp : 0 < p) (hp₂ : p ≤ 2)
    (F : Measure (Fin 5 → ℝ)) [IsGaussian F] (hμ : ∀ i, (∫ y, y i ∂F) = trend i)
    (hC : ∀ i j, covariance (fun y => y i) (fun y => y j) F =
      ((1 : ℝ) • LagCorrelationKernels.exponential 3 5) i j) (ij : Fin 5 × Fin 5) :
    |(approximatePairMean (2 * p) ij - (approximatePairMean p ij)^2) -
      variance (VariogramScore.differencePower p ij) F| ≤
      momentTolerance + (2 * |pairMoment p F ij| * momentTolerance + momentTolerance^2) := by
  rw [power_variance p hp]
  exact VariogramMomentError.variance_error_of_moment_bounds _ _ _ _ _ _
    (section_three_a_pair_error p hp (by linarith) F hμ hC ij)
    (section_three_a_pair_error (2 * p) (by positivity) (by linarith) F hμ hC ij)

theorem section_three_a_expected_ensemble_score_error {Member Ω : Type*}
    [Fintype Member] [Nonempty Member] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (p : ℝ) (hp : 0 < p) (hp₂ : p ≤ 2)
    (F G : Measure (Fin 5 → ℝ)) [IsGaussian F] [IsGaussian G]
    (hμ : ∀ i, (∫ y, y i ∂F) = trend i)
    (hC : ∀ i j, covariance (fun y => y i) (fun y => y j) F =
      ((1 : ℝ) • LagCorrelationKernels.exponential 3 5) i j)
    (weight : Fin 5 × Fin 5 → ℝ) (draw : Member → Ω → Fin 5 → ℝ)
    (hmap : ∀ m, P.map (draw m) = F) (hm : ∀ m, Measurable (draw m))
    (hi : Pairwise fun m n => IndepFun (draw m) (draw n) P) :
    |(∑ ij, weight ij * (pairMoment (2 * p) G ij - (pairMoment p G ij)^2 +
        (pairMoment p G ij - approximatePairMean p ij)^2 +
        (approximatePairMean (2 * p) ij - (approximatePairMean p ij)^2) / (Fintype.card Member : ℝ))) -
      ∫ y, ∫ ω, VariogramScore.score p weight (SquaredFeatureScore.ensemble (fun m => draw m ω)) y ∂P ∂G| ≤
      ∑ ij, |weight ij| * (2 * |pairMoment p G ij - pairMoment p F ij| * momentTolerance +
        momentTolerance^2 +
        (momentTolerance + (2 * |pairMoment p F ij| * momentTolerance + momentTolerance^2)) /
          (Fintype.card Member : ℝ)) := by
  rw [gaussian_expected_ensemble_score p hp weight F G draw hmap hm hi,
    Finset.sum_div, ← Finset.sum_add_distrib]
  simp_rw [mul_div_assoc, ← mul_add]
  exact VariogramMomentError.weighted_sum_error weight _ _ _ fun ij =>
    VariogramMomentError.expected_pair_error_of_moment_bounds _ _ _ _ _ _ _ _ _ (by positivity)
      (section_three_a_pair_error p hp (by linarith) F hμ hC ij)
      (section_three_a_pair_error (2 * p) (by positivity) (by linarith) F hμ hC ij)

end

end GeoLean.Statistics.ScheuererHamillVariogramTruncation
