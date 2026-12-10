import GeoLean.Statistics.ContinuousRankedProbabilityScore

/-!
# Probability-weighted representation of the continuous ranked probability score

The pairwise absolute difference splits at a strict and a weak comparison.
The resulting probability-weighted moments use the left and right CDF
values. The two terms coincide for atomless forecast laws.
-/

namespace GeoLean.Statistics.ProbabilityWeightedCRPS

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf distance score score_eq_energy)

noncomputable section

/-- The probability of a realization strictly below a given level. -/
def leftCdf (F : Measure ℝ) (t : ℝ) : ℝ := F.real (Iio t)

private theorem cut_weighted_integrable_and_integral (F : Measure ℝ)
    [IsProbabilityMeasure F] (hF : Integrable id F) (cut : ℝ → Set ℝ)
    (hcut : ∀ x, MeasurableSet (cut x))
    (hregion : MeasurableSet {xy : ℝ × ℝ | xy.2 ∈ cut xy.1}) :
    let g := {xy : ℝ × ℝ | xy.2 ∈ cut xy.1}.indicator Prod.fst
    Integrable g (F.prod F) ∧ (∫ xy, g xy ∂F.prod F) = ∫ x, x * F.real (cut x) ∂F := by
  let g : ℝ × ℝ → ℝ := {xy : ℝ × ℝ | xy.2 ∈ cut xy.1}.indicator Prod.fst
  have hmeas : Measurable g := measurable_fst.indicator hregion
  have hint : Integrable g (F.prod F) := by
    apply (hF.norm.comp_fst F).mono' hmeas.aestronglyMeasurable
    filter_upwards with xy
    by_cases h : xy.2 ∈ cut xy.1 <;> simp [g, h]
  refine ⟨hint, ?_⟩
  rw [integral_prod g hint]
  have hslice (x : ℝ) : (∫ y, g (x, y) ∂F) = x * F.real (cut x) := by
    have heq : (fun y => g (x, y)) = (cut x).indicator (fun _ => x) := by
      funext y
      simp [g, indicator]
    rw [heq, integral_indicator_const x (hcut x), smul_eq_mul, mul_comm]
  simp_rw [hslice]

theorem pair_expectation_probability_weighted (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable id F) :
    EnergyScore.pairExpectation distance F F / 2 =
      (∫ x, x * cdf F x ∂F) + (∫ x, x * leftCdf F x ∂F) - ∫ x, x ∂F := by
  let weak : ℝ × ℝ → ℝ := {xy : ℝ × ℝ | xy.2 ∈ Iic xy.1}.indicator Prod.fst
  let strict : ℝ × ℝ → ℝ := {xy : ℝ × ℝ | xy.2 ∈ Iio xy.1}.indicator Prod.fst
  have ⟨hw, hew⟩ : Integrable weak (F.prod F) ∧
      (∫ xy, weak xy ∂F.prod F) = ∫ x, x * cdf F x ∂F :=
    cut_weighted_integrable_and_integral F hF Iic (fun _ => measurableSet_Iic)
      (measurableSet_le measurable_snd measurable_fst)
  have ⟨hs, hes⟩ : Integrable strict (F.prod F) ∧
      (∫ xy, strict xy ∂F.prod F) = ∫ x, x * leftCdf F x ∂F :=
    cut_weighted_integrable_and_integral F hF Iio (fun _ => measurableSet_Iio)
      (measurableSet_lt measurable_snd measurable_fst)
  change Integrable weak (F.prod F) at hw
  change (∫ xy, weak xy ∂F.prod F) = _ at hew
  change Integrable strict (F.prod F) at hs
  change (∫ xy, strict xy ∂F.prod F) = _ at hes
  have hswap : Integrable (fun xy => strict xy.swap) (F.prod F) := hs.swap
  have hplus : Integrable (fun xy => weak xy + strict xy.swap) (F.prod F) := hw.add hswap
  have he (xy : ℝ × ℝ) : distance xy / 2 =
      (weak xy + strict xy.swap) - (xy.1 + xy.2) / 2 := by
    by_cases h : xy.2 ≤ xy.1
    · simp [weak, strict, h, not_lt_of_ge h, distance, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
    · have h' := lt_of_not_ge h
      simp [weak, strict, h, h', distance, abs_of_nonpos (sub_nonpos.mpr h'.le)]
      ring
  have hfirst : Integrable (fun xy : ℝ × ℝ => xy.1) (F.prod F) := hF.comp_fst F
  have hsecond : Integrable (fun xy : ℝ × ℝ => xy.2) (F.prod F) := hF.comp_snd F
  have havg : Integrable (fun xy : ℝ × ℝ => (xy.1 + xy.2) / 2) (F.prod F) :=
    (hfirst.add hsecond).div_const _
  rw [EnergyScore.pairExpectation, ← integral_div]
  simp_rw [he]
  rw [integral_sub hplus havg, integral_add hw hswap, integral_div, integral_add hfirst hsecond,
    integral_prod_swap strict, hew, hes]
  rw [integral_fun_fst (fun x : ℝ => x), integral_fun_snd (fun x : ℝ => x)]
  simp only [measureReal_univ_eq_one, one_smul, cdf, leftCdf]
  ring

theorem score_eq_probability_weighted (F : Measure ℝ) [IsProbabilityMeasure F]
    (hF : Integrable id F) (y : ℝ) :
    score F y = (∫ x, |x - y| ∂F) + (∫ x, x ∂F) -
      ((∫ x, x * cdf F x ∂F) + (∫ x, x * leftCdf F x ∂F)) := by
  rw [score_eq_energy F hF, EnergyScore.score, pair_expectation_probability_weighted F hF]
  simp only [distance]
  ring

theorem cdf_eq_left_of_noAtoms (F : Measure ℝ) [NoAtoms F] (x : ℝ) : cdf F x = leftCdf F x := by
  have h : Iio x =ᵐ[F] Iic x := Iio_ae_eq_Iic
  rw [cdf, leftCdf, Measure.real, Measure.real, measure_congr h]

theorem score_eq_pwm_of_noAtoms (F : Measure ℝ) [IsProbabilityMeasure F] [NoAtoms F]
    (hF : Integrable id F) (y : ℝ) :
    score F y = (∫ x, |x - y| ∂F) + (∫ x, x ∂F) - 2 * ∫ x, x * cdf F x ∂F := by
  rw [score_eq_probability_weighted F hF]
  simp_rw [← cdf_eq_left_of_noAtoms F]
  ring

end

end GeoLean.Statistics.ProbabilityWeightedCRPS
