import GeoLean.Analysis

open scoped BigOperators NNReal
open MeasureTheory ProbabilityTheory

namespace GeoLean.Analysis

/-- Two-sided Hoeffding for a fixed independent bounded sample. All probabilistic
    premises are visible; this does not establish that a recorded study is iid. -/
theorem bounded_mean_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X : Fin n → Ω → ℝ) (a b mean radius : ℝ)
    (hab : a < b) (hradius : 0 ≤ radius)
    (independent : iIndepFun X μ)
    (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (expectation : ∀ i, ∫ ω, X i ω ∂μ = mean) :
    μ.real {ω | radius < |(∑ i, X i ω) / (n : ℝ) - mean|} ≤
      2 * Real.exp (-2 * n * radius ^ 2 / (b - a) ^ 2) := by
  let Y : Fin n → Ω → ℝ := fun i ω ↦ X i ω - mean
  let c : ℝ≥0 := (‖b - a‖₊ / 2) ^ 2
  have subgaussian : ∀ i, HasSubgaussianMGF (Y i) c μ := by
    intro i
    simpa only [expectation i] using hasSubgaussianMGF_of_mem_Icc (measurable i) (bounded i)
  have centered_independent : iIndepFun Y μ := by
    exact independent.comp (fun _ x ↦ x - mean) (fun _ ↦ measurable_id.sub_const mean)
  have hnreal : (0 : ℝ) < n := by exact_mod_cast hn
  have raw := independent_sum_absolute_tail μ Y (fun _ ↦ c) centered_independent subgaussian
    ((n : ℝ) * radius) (mul_nonneg hnreal.le hradius)
  have inclusion : {ω | radius < |(∑ i, X i ω) / (n : ℝ) - mean|} ⊆
      {ω | (n : ℝ) * radius ≤ |∑ i, Y i ω|} := by
    intro ω h
    change radius < |(∑ i, X i ω) / (n : ℝ) - mean| at h
    have identity : (∑ i, Y i ω) = (n : ℝ) * ((∑ i, X i ω) / (n : ℝ) - mean) := by
      simp only [Y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp
    change (n : ℝ) * radius ≤ |∑ i, Y i ω|
    rw [identity,abs_mul,abs_of_pos hnreal]
    exact mul_le_mul_of_nonneg_left h.le hnreal.le
  have coefficient : ((∑ _ : Fin n, c : ℝ≥0) : ℝ) = (n : ℝ) * ((b - a) ^ 2 / 4) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, c, NNReal.coe_pow, NNReal.coe_div,
      NNReal.coe_ofNat, coe_nnnorm, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hab)]
    ring
  have exponent : -((n : ℝ) * radius) ^ 2 / (2 * ((∑ _ : Fin n, c : ℝ≥0) : ℝ)) =
      -2 * n * radius ^ 2 / (b - a) ^ 2 := by
    rw [coefficient]
    field_simp
    ring
  exact (measureReal_mono inclusion).trans (by simpa only [exponent] using raw)


/-- Turn an exact positive exponential lower witness into the requested tail risk. -/
theorem exponential_tail_from_lower (z δ : ℝ) (hδ : 0 < δ)
    (lower : 2 / δ ≤ Real.exp z) : 2 * Real.exp (-z) ≤ δ := by
  have product : 2 ≤ δ * Real.exp z := by
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp lower
  have bound : 2 / Real.exp z ≤ δ := (div_le_iff₀ (Real.exp_pos z)).mpr product
  simpa only [Real.exp_neg,div_eq_mul_inv] using bound

/-- Complete fixed-N numerical/statistical composition. Per-draw bounds may depend
    on the whole execution trace, provided they enclose every retained observation.
    This accommodates retries and full-support solver-failure fallbacks. -/
theorem certified_enclosed_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (X lower upper : Fin n → Ω → ℝ) (a b mean radius δ : ℝ)
    (hab : a < b) (hradius : 0 ≤ radius) (hδ : 0 < δ)
    (independent : iIndepFun X μ)
    (measurable : ∀ i, AEMeasurable (X i) μ)
    (bounded : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc a b)
    (expectation : ∀ i, ∫ ω, X i ω ∂μ = mean)
    (enclosure : ∀ i ω, lower i ω ≤ X i ω ∧ X i ω ≤ upper i ω)
    (witness : 2 / δ ≤ Real.exp (2 * n * radius ^ 2 / (b-a)^2)) :
    μ.real {ω | ¬ ((∑ i, lower i ω) / (n : ℝ) - radius ≤ mean ∧
      mean ≤ (∑ i, upper i ω) / (n : ℝ) + radius)} ≤ δ := by
  have hnreal : (0 : ℝ) ≤ n := by positivity
  apply numerical_statistical_composition μ
    (fun ω ↦ (∑ i, X i ω) / (n : ℝ))
    (fun ω ↦ (∑ i, lower i ω) / (n : ℝ))
    (fun ω ↦ (∑ i, upper i ω) / (n : ℝ)) mean radius δ
    (fun ω ↦ mean_enclosure (fun i ↦ lower i ω) (fun i ↦ X i ω)
      (fun i ↦ upper i ω) n hnreal (fun i ↦ enclosure i ω))
  have concentration := bounded_mean_tail μ n hn X a b mean radius hab hradius
    independent measurable bounded expectation
  have risk := exponential_tail_from_lower (2 * n * radius ^ 2 / (b-a)^2) δ hδ witness
  apply concentration.trans
  simpa only [neg_mul, neg_div] using risk

/-- Read a bound on the failure event as a lower probability of its exact
measurable success event under the same probability law. -/
theorem coverage_probability_of_failure_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (success : Set Ω) (measurable : MeasurableSet success) (δ : ℝ)
    (failure : μ.real successᶜ ≤ δ) : 1 - δ ≤ μ.real success := by
  have total := measureReal_add_measureReal_compl (μ := μ) measurable
  rw [measureReal_univ_eq_one] at total
  linarith

end GeoLean.Analysis
