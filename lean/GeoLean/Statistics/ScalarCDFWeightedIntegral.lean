import GeoLean.Statistics.ScalarCRPSTruncatedMoments

/-!
# Probability-weighted integrals over the real line

Reversing the order of integration exchanges a CDF weight for an upper
tail integral. Atomlessness makes the strict and weak upper tails
equivalent. This applies to signed integrable quantities.
-/

namespace GeoLean.Statistics.ScalarCDFWeightedIntegral

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score)

noncomputable section

theorem cdf_measurable (F : Measure ℝ) [IsProbabilityMeasure F] :
    Measurable (cdf F) := by
  have h : cdf F = (ProbabilityTheory.cdf F : ℝ → ℝ) :=
    funext fun x => (ProbabilityTheory.cdf_eq_real F x).symm
  rw [h]
  exact (ProbabilityTheory.monotone_cdf F).measurable

theorem integrable_mul_cdf (F : Measure ℝ) [IsProbabilityMeasure F]
    {f : ℝ → ℝ} (hf : Integrable f F) : Integrable (fun x => f x * cdf F x) F := by
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul (cdf_measurable F).aestronglyMeasurable)
  filter_upwards with x
  have h₀ : 0 ≤ cdf F x := measureReal_nonneg
  have h₁ : cdf F x ≤ 1 := by
    rw [cdf, ← ProbabilityTheory.cdf_eq_real F x]
    exact ProbabilityTheory.cdf_le_one F x
  simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg h₀]
  exact mul_le_of_le_one_right (abs_nonneg _) h₁

theorem cdf_weighted_integral_eq_upper (F : Measure ℝ) [IsProbabilityMeasure F]
    [NoAtoms F] {f : ℝ → ℝ} (hf : Integrable f F) :
    (∫ x, f x * cdf F x ∂F) = ∫ y, ∫ x in Ioi y, f x ∂F ∂F := by
  let s : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let g := s.indicator (fun p : ℝ × ℝ => f p.1)
  have hs : MeasurableSet s := measurableSet_le measurable_snd measurable_fst
  have hg : Integrable g (F.prod F) := (hf.comp_fst F).indicator hs
  have hleft (x : ℝ) : (fun y => g (x, y)) = (Iic x).indicator (fun _ => f x) := by
    funext y
    simp [g, s, indicator]
  have hright (y : ℝ) : (fun x => g (x, y)) = (Ici y).indicator f := by
    funext x
    simp [g, s, indicator]
  calc
    _ = ∫ p, g p ∂F.prod F := by
      rw [integral_prod g hg]
      simp_rw [hleft, integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_comm (F.real _), cdf]
    _ = _ := by
      rw [integral_prod_symm g hg]
      simp_rw [hright, integral_indicator measurableSet_Ici, setIntegral_congr_set Ioi_ae_eq_Ici]

theorem integral_cdf (F : Measure ℝ) [IsProbabilityMeasure F] [NoAtoms F] :
    (∫ x, cdf F x ∂F) = 1 / 2 := by
  have h := cdf_weighted_integral_eq_upper F (integrable_const (1 : ℝ))
  have hci : Integrable (cdf F) F := by
    simpa only [one_mul] using integrable_mul_cdf F (integrable_const (1 : ℝ))
  have htail (x : ℝ) : F.real (Ioi x) = 1 - cdf F x := by
    rw [cdf, ← compl_Iic, measureReal_compl measurableSet_Iic, measureReal_univ_eq_one]
  simp only [one_mul, setIntegral_const, smul_eq_mul, mul_one, htail] at h
  rw [integral_sub (integrable_const 1) hci, integral_const, measureReal_univ_eq_one, one_smul] at h
  linarith

theorem score_eq_centered_lower_and_weighted (F : Measure ℝ)
    [IsProbabilityMeasure F] [NoAtoms F] (hF : Integrable id F) (c y : ℝ) :
    score F y = (y - c) * (2 * cdf F y - 1) + 2 * ((∫ x, (x - c) ∂F) -
      (∫ x in Iic y, (x - c) ∂F) - ∫ x, (x - c) * cdf F x ∂F) := by
  have hi : Integrable (fun x : ℝ => x) F := hF
  have hci : Integrable (cdf F) F := by
    simpa only [one_mul] using integrable_mul_cdf F (integrable_const (1 : ℝ))
  have hw : Integrable (fun x => x * cdf F x) F := integrable_mul_cdf F hi
  rw [ScalarCRPSTruncatedMoments.score_eq_lower_moment_and_weighted_cdf F hF,
    integral_sub hi (integrable_const c),
    integral_sub hi.integrableOn (integrable_const c).integrableOn,
    integral_const, setIntegral_const, measureReal_univ_eq_one, one_smul, smul_eq_mul]
  simp_rw [sub_mul]
  rw [integral_sub hw (hci.const_mul c), integral_const_mul, integral_cdf]
  unfold cdf
  ring

end

end GeoLean.Statistics.ScalarCDFWeightedIntegral
