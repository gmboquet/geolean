import GeoLean.Statistics.AutoregressiveMoments
import GeoLean.Statistics.GaussianDifferenceMoments
import GeoLean.Statistics.GaussianMatrixLaw
import GeoLean.Statistics.LagCorrelationKernels
import GeoLean.Statistics.ScheuererHamillEnsemble

/-!
# Gaussian variogram moments and lag models in Scheuerer and Hamill (2015)

Section 2 gives the first and second powered-difference moments for an
equal-mean jointly Gaussian law. Equation (5) is the exponential
correlation of a stationary unit-variance AR(1) recurrence. The alternative
correlations in Section 3c are the reciprocal and damped cosine kernels.
-/

namespace GeoLean.Statistics.ScheuererHamillGaussianVariogram

open MeasureTheory ProbabilityTheory GaussianAbsoluteMoments GaussianDifferenceMoments
open scoped BigOperators NNReal ENNReal

noncomputable section

variable {Site Ω : Type*} [Fintype Site]

theorem section_two_gaussian_absolute (P : Measure (Site → ℝ)) [IsGaussian P] (i j : Site)
    (hm : (∫ y, y i ∂P) = ∫ y, y j ∂P) :
    let v := differenceVariance P i j
    (∫ y, |y i - y j| ^ (1 : ℝ) ∂P) = Real.sqrt (2 / Real.pi) * Real.sqrt v ∧
      variance (fun y => |y i - y j| ^ (1 : ℝ)) P = (1 - 2 / Real.pi) * v := by
  have hv := differenceVariance_nonnegative P i j
  have h1 := absolute_difference_moments P i j hm 1 one_pos
  have hTwo := moment_two (differenceVariance P i j).toNNReal
  have hOne := moment_one (differenceVariance P i j).toNNReal
  dsimp only at h1 ⊢
  rw [h1.1, h1.2, hOne, mul_one, hTwo, Real.coe_toNNReal _ hv, Real.sq_sqrt (by positivity)]
  rw [show 2 * differenceVariance P i j / Real.pi = (2 / Real.pi) * differenceVariance P i j by ring,
    Real.sqrt_mul (by positivity : 0 ≤ 2 / Real.pi)]
  exact ⟨rfl, by ring⟩

theorem section_two_gaussian_squared (P : Measure (Site → ℝ)) [IsGaussian P] (i j : Site)
    (hm : (∫ y, y i ∂P) = ∫ y, y j ∂P) :
    let v := differenceVariance P i j
    (∫ y, |y i - y j| ^ (2 : ℝ) ∂P) = v ∧
      variance (fun y => |y i - y j| ^ (2 : ℝ)) P = 2 * v^2 := by
  have hv := differenceVariance_nonnegative P i j
  have h := absolute_difference_moments P i j hm 2 zero_lt_two
  dsimp only at h ⊢
  rw [h.1, h.2, moment_two, show (2 * 2 : ℝ) = 4 by norm_num, moment_four, Real.coe_toNNReal _ hv]
  exact ⟨rfl, by ring⟩

private theorem gaussian_variogram_family (P : Measure (Site → ℝ)) [IsGaussian P] (p : ℝ) :
    P ∈ VariogramScore.lawFamily p := by
  exact ⟨inferInstance, fun i => IsGaussian.memLp_dual P
    (ContinuousLinearMap.proj i : (Site → ℝ) →L[ℝ] ℝ) _ ENNReal.ofReal_ne_top⟩

theorem centered_gaussian_expected_gap (p : ℝ) (hp : 0 < p) (weight : Site × Site → ℝ)
    (F G : Measure (Site → ℝ)) [IsGaussian F] [IsGaussian G]
    (hF : ∀ i j, (∫ y, y i ∂F) = ∫ y, y j ∂F)
    (hG : ∀ i j, (∫ y, y i ∂G) = ∫ y, y j ∂G) :
    (∫ y, VariogramScore.score p weight F y ∂G) -
      (∫ y, VariogramScore.score p weight G y ∂G) =
      ∑ ij, weight ij * (moment p (differenceVariance G ij.1 ij.2).toNNReal -
        moment p (differenceVariance F ij.1 ij.2).toNNReal)^2 := by
  rw [VariogramScore.expected_gap p hp weight F G (gaussian_variogram_family G p)]
  have h (P : Measure (Site → ℝ)) [IsGaussian P]
      (hm : ∀ i j, (∫ y, y i ∂P) = ∫ y, y j ∂P) (ij : Site × Site) :
      (∫ y, VariogramScore.differencePower p ij y ∂P) =
        moment p (differenceVariance P ij.1 ij.2).toNNReal :=
    (absolute_difference_moments P ij.1 ij.2 (hm ij.1 ij.2) p hp).1
  simp_rw [h F hF, h G hG]

theorem centered_gaussian_ensemble_penalty [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Member : Type*} [Fintype Member] [Nonempty Member]
    (p : ℝ) (hp : 0 < p) (weight : Site × Site → ℝ)
    (F : Measure (Site → ℝ)) [IsGaussian F]
    (hF : ∀ i j, (∫ y, y i ∂F) = ∫ y, y j ∂F)
    (draw : Member → Ω → Site → ℝ) (y : Site → ℝ)
    (hmap : ∀ m, P.map (draw m) = F) (hm : ∀ m, Measurable (draw m))
    (hi : Pairwise fun m n => IndepFun (draw m) (draw n) P) :
    (∫ ω, VariogramScore.score p weight (SquaredFeatureScore.ensemble (fun m => draw m ω)) y ∂P) =
      VariogramScore.score p weight F y +
        (∑ ij, weight ij * (moment (2 * p) (differenceVariance F ij.1 ij.2).toNNReal -
          (moment p (differenceVariance F ij.1 ij.2).toNNReal)^2)) / (Fintype.card Member : ℝ) := by
  rw [ScheuererHamillEnsemble.expected_empirical_score p hp weight F
    (gaussian_variogram_family F p) draw y hmap hm hi]
  have hv (ij : Site × Site) :
      variance (VariogramScore.differencePower p ij) F =
        moment (2 * p) (differenceVariance F ij.1 ij.2).toNNReal -
          (moment p (differenceVariance F ij.1 ij.2).toNNReal)^2 :=
    (absolute_difference_moments F ij.1 ij.2 (hF ij.1 ij.2) p hp).2
  simp_rw [hv]

theorem equation_five_unit_ar_covariance [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (r : ℝ) (initial : Ω → ℝ) (innovation : ℕ → Ω → ℝ)
    (h₀ : MemLp initial 2 P) (hε : ∀ n, MemLp (innovation n) 2 P)
    (hc₀ : ∀ j, covariance initial (innovation j) P = 0)
    (hcε : ∀ i j, i < j → covariance (innovation i) (innovation j) P = 0)
    (hv₀ : variance initial P = 1)
    (hvε : ∀ n, variance (innovation n) P = 1 - Real.exp (-(1 / r))^2) (i j : ℕ) :
    let Y := AutoregressiveMoments.state (Real.exp (-(1 / r))) initial innovation
    covariance (Y i) (Y j) P = Real.exp (-|(i : ℝ) - j| / r) := by
  dsimp only
  have hv (n : ℕ) : variance (innovation n) P = (1 - Real.exp (-(1 / r))^2) * 1 := by
    rw [mul_one, hvε]
  rw [AutoregressiveMoments.state_covariance h₀ hε hc₀ hcε 1 hv₀ hv i j, mul_one,
    ← Real.exp_nat_mul, LagCorrelationKernels.cast_lag]
  congr 1
  ring

theorem sections_three_a_c_covariances :
    (LagCorrelationKernels.exponential 3 5).PosDef ∧
    (LagCorrelationKernels.exponential 2 15).PosDef ∧
    (LagCorrelationKernels.exponential 3 15).PosDef ∧
    (LagCorrelationKernels.exponential (9 / 2) 15).PosDef ∧
    (LagCorrelationKernels.reciprocal 3 15).PosDef ∧
    (LagCorrelationKernels.oscillatory 4 (Real.pi / 2) (1 / 4) 15).PosDef := by
  exact ⟨LagCorrelationKernels.exponential_posDef (by norm_num) _,
    LagCorrelationKernels.exponential_posDef (by norm_num) _,
    LagCorrelationKernels.exponential_posDef (by norm_num) _,
    LagCorrelationKernels.exponential_posDef (by norm_num) _,
    LagCorrelationKernels.reciprocal_posDef (by norm_num) _,
    LagCorrelationKernels.oscillatory_posDef (by norm_num) (by norm_num) (by norm_num) _⟩

theorem exponential_model_law (n : ℕ) (mean : Fin n → ℝ) {r v : ℝ} (hr : 0 < r) (hv : 0 < v) :
    GaussianMatrixLaw.realizes mean (v • LagCorrelationKernels.exponential r n) :=
  GaussianMatrixLaw.exists_with_mean_covariance _ _
    ((LagCorrelationKernels.exponential_posDef hr n).smul hv)

theorem section_three_a_forecast_laws :
    GaussianMatrixLaw.realizes ![-1 / 2, -1 / 4, 0, 1 / 4, 1 / 2]
        ((1 : ℝ) • LagCorrelationKernels.exponential 3 5) ∧
    GaussianMatrixLaw.realizes 0 ((1 : ℝ) • LagCorrelationKernels.exponential 3 5) ∧
    GaussianMatrixLaw.realizes 0 ((3 / 2 : ℝ) • LagCorrelationKernels.exponential 3 5) ∧
    GaussianMatrixLaw.realizes 0 ((6667 / 10000 : ℝ) • LagCorrelationKernels.exponential 3 5) := by
  exact ⟨exponential_model_law 5 _ (r := 3) (v := 1) (by norm_num) (by norm_num),
    exponential_model_law 5 0 (r := 3) (v := 1) (by norm_num) (by norm_num),
    exponential_model_law 5 0 (r := 3) (v := 3 / 2) (by norm_num) (by norm_num),
    exponential_model_law 5 0 (r := 3) (v := 6667 / 10000) (by norm_num) (by norm_num)⟩

theorem section_three_c_alternative_laws :
    GaussianMatrixLaw.realizes 0 (LagCorrelationKernels.reciprocal 3 15) ∧
    GaussianMatrixLaw.realizes 0 (LagCorrelationKernels.oscillatory 4 (Real.pi / 2) (1 / 4) 15) :=
  ⟨GaussianMatrixLaw.exists_centered_with_covariance _ sections_three_a_c_covariances.2.2.2.2.1,
    GaussianMatrixLaw.exists_centered_with_covariance _ sections_three_a_c_covariances.2.2.2.2.2⟩

end

end GeoLean.Statistics.ScheuererHamillGaussianVariogram
