import GeoLean.Statistics.SquaredFeatureScore

/-!
# Sampling error from substituting a finite ensemble feature mean

The expected squared score of an unbiased ensemble mean adds its variance
to the population score. For pairwise independent members with equal
variance, the added term is the common variance divided by the ensemble
size. The covariance form also applies to dependent ensembles.
-/

namespace GeoLean.Statistics.FiniteEnsembleRisk

open MeasureTheory ProbabilityTheory
open scoped BigOperators

noncomputable section

variable {Ω Member : Type*} [MeasurableSpace Ω] [Fintype Member]

def sampleMean (sample : Member → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ m, sample m ω) / (Fintype.card Member : ℝ)

theorem sampleMean_memLp {P : Measure Ω} {sample : Member → Ω → ℝ}
    (h : ∀ m, MemLp (sample m) 2 P) :
    MemLp (sampleMean sample) 2 P := by
  unfold sampleMean
  simp only [div_eq_inv_mul]
  exact (memLp_finset_sum Finset.univ (fun m _ => h m)).const_mul (Fintype.card Member : ℝ)⁻¹

theorem expected_sampleMean [Nonempty Member] {P : Measure Ω} [IsProbabilityMeasure P]
    {sample : Member → Ω → ℝ} {mean : ℝ}
    (h : ∀ m, MemLp (sample m) 2 P) (hmean : ∀ m, (∫ ω, sample m ω ∂P) = mean) :
    (∫ ω, sampleMean sample ω ∂P) = mean := by
  have hm : (Fintype.card Member : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold sampleMean
  rw [integral_div, integral_finset_sum _ (fun m _ => (h m).integrable (by norm_num))]
  simp [hmean, hm, mul_div_cancel_left₀]

theorem variance_sampleMean_covariance {P : Measure Ω} [IsProbabilityMeasure P]
    {sample : Member → Ω → ℝ} (h : ∀ m, MemLp (sample m) 2 P) :
    variance (sampleMean sample) P =
      (∑ m, ∑ n, covariance (sample m) (sample n) P) / (Fintype.card Member : ℝ) ^ 2 := by
  unfold sampleMean
  simp only [div_eq_inv_mul]
  rw [variance_mul, variance_fun_sum h]
  simp [inv_pow]

theorem variance_sampleMean_independent [Nonempty Member] {P : Measure Ω} [IsProbabilityMeasure P]
    {sample : Member → Ω → ℝ} {spread : ℝ} (h : ∀ m, MemLp (sample m) 2 P)
    (hvar : ∀ m, variance (sample m) P = spread)
    (hind : Pairwise fun m n => IndepFun (sample m) (sample n) P) :
    variance (sampleMean sample) P = spread / (Fintype.card Member : ℝ) := by
  have hm : (Fintype.card Member : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum := IndepFun.variance_sum (s := Finset.univ) (fun m _ => h m)
    (by intro _ _ _ _ hmn; exact hind hmn)
  simp only [hvar, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  unfold sampleMean
  simp only [div_eq_inv_mul]
  rw [variance_mul, show (fun ω => ∑ m, sample m ω) = ∑ m, sample m from by
    funext ω; rw [Finset.sum_apply], hsum]
  field_simp [hm]

/-- The deterministic verifying observation and the generating probability
law are fixed. Randomness comes from the sampled forecast ensemble. -/
theorem squared_risk_independent [Nonempty Member] {P : Measure Ω} [IsProbabilityMeasure P]
    {sample : Member → Ω → ℝ} (observation mean spread : ℝ) (h : ∀ m, MemLp (sample m) 2 P)
    (hmean : ∀ m, (∫ ω, sample m ω ∂P) = mean) (hvar : ∀ m, variance (sample m) P = spread)
    (hind : Pairwise fun m n => IndepFun (sample m) (sample n) P) :
    (∫ ω, (observation - sampleMean sample ω) ^ 2 ∂P) =
      (observation - mean) ^ 2 + spread / (Fintype.card Member : ℝ) := by
  have hv := variance_sampleMean_independent h hvar hind
  have hm := expected_sampleMean h hmean
  have h' := AffineErrorMoments.mse_eq_variance_add_mean_sq
    (memLp_const observation : MemLp (fun _ : Ω => observation) 2 P) (sampleMean_memLp h)
  rw [show (fun _ : Ω => observation) - sampleMean sample =
    (fun ω => observation - sampleMean sample ω) from rfl,
    variance_const_sub (sampleMean_memLp h).aestronglyMeasurable, hv, hm] at h'
  simpa [add_comm] using h'

/-- Push the sample law through the selected feature before applying the
independent-ensemble calculation. -/
theorem squared_risk_of_forecast_law [Nonempty Member] {X : Type*} [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] (Q : Measure X) (feature : X → ℝ)
    (hf : Measurable feature) (hL2 : MemLp feature 2 Q) (sample : Member → Ω → X)
    (hmap : ∀ m, P.map (sample m) = Q) (hmeas : ∀ m, Measurable (sample m))
    (hind : Pairwise fun m n => IndepFun (sample m) (sample n) P) (observation : ℝ) :
    (∫ ω, (observation - sampleMean (fun m => feature ∘ sample m) ω) ^ 2 ∂P) =
      (observation - ∫ x, feature x ∂Q) ^ 2 + variance feature Q / (Fintype.card Member : ℝ) := by
  apply squared_risk_independent
  · intro m
    apply (memLp_map_measure_iff hf.aestronglyMeasurable (hmeas m).aemeasurable).1
    rwa [hmap m]
  · intro m
    change (∫ ω, feature (sample m ω) ∂P) = _
    rw [← integral_map (hmeas m).aemeasurable hf.aestronglyMeasurable, hmap m]
  · intro m
    rw [← variance_map hf.aemeasurable (hmeas m).aemeasurable, hmap m]
  · intro m n hmn
    exact (hind hmn).comp hf hf

end

end GeoLean.Statistics.FiniteEnsembleRisk
