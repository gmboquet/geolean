import Mathlib

/-!
# Bounded Poisson components for the TRiPS source review

This module formalizes equations (2.1)--(2.3) as real-valued mass and
likelihood functions.  The zero-truncated mass is extended by zero at `k = 0`
so that its normalization over `ℕ` is meaningful.  Equation (2.3) prints
`max`, not `argmax`; `printedRateMax` preserves that notation without claiming
existence, uniqueness, or a maximizer.
-/

namespace GeoLean.Statistics.TRiPSPoisson

open scoped BigOperators

noncomputable section

/-- Poisson probability mass with real mean `μ` at a natural-number count. -/
def poissonMass (μ : ℝ) (k : ℕ) : ℝ :=
  μ ^ k / (k.factorial : ℝ) * Real.exp (-μ)

/-- Zero-truncated Poisson mass, extended by zero at the excluded count. -/
def zeroTruncatedPoissonMass (μ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0 else poissonMass μ k / (1 - Real.exp (-μ))

/-- The finite product in the stagewise TRiPS likelihood. -/
def finiteProductLikelihood {ι : Type*} (s : Finset ι)
    (lambda duration : ℝ) (observations : ι → ℕ) : ℝ :=
  ∏ i ∈ s, zeroTruncatedPoissonMass (lambda * duration) (observations i)

/-- The printed `max` in (2.3), represented as a supremum of objective values.
This is deliberately not an `argmax` and carries no existence claim. -/
def printedRateMax {ι : Type*} (s : Finset ι)
    (duration : ℝ) (observations : ι → ℕ) : ℝ :=
  sSup (Set.range (fun lambda : ℝ => finiteProductLikelihood s lambda duration observations))

/-- Equation (2.3) read literally as an equality with the printed maximum. -/
def PrintedRateMaxEquation {ι : Type*} (s : Finset ι)
    (lambdaHat duration : ℝ) (observations : ι → ℕ) : Prop :=
  lambdaHat = printedRateMax s duration observations

lemma exp_eq_tsum_pow_div_factorial (x : ℝ) :
    Real.exp x = ∑' n : ℕ, x ^ n / (n.factorial : ℝ) := by
  rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

lemma summable_poissonMass (μ : ℝ) : Summable (poissonMass μ) := by
  exact (Real.summable_pow_div_factorial μ).mul_right (Real.exp (-μ))

@[simp] lemma poissonMass_zero (μ : ℝ) : poissonMass μ 0 = Real.exp (-μ) := by
  simp [poissonMass]

lemma poissonMass_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (k : ℕ) :
    0 ≤ poissonMass μ k := by
  exact mul_nonneg (div_nonneg (pow_nonneg hμ _) (Nat.cast_nonneg _))
    (Real.exp_pos _).le

lemma poissonMass_pos {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    0 < poissonMass μ k := by
  have hfact : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  exact mul_pos (div_pos (pow_pos hμ _) hfact) (Real.exp_pos _)

@[simp] lemma zeroTruncatedPoissonMass_zero (μ : ℝ) :
    zeroTruncatedPoissonMass μ 0 = 0 := by
  simp [zeroTruncatedPoissonMass]

lemma zeroTruncatedPoissonMass_of_ne_zero {μ : ℝ} {k : ℕ} (hk : k ≠ 0) :
    zeroTruncatedPoissonMass μ k = poissonMass μ k / (1 - Real.exp (-μ)) := by
  simp [zeroTruncatedPoissonMass, hk]

lemma one_sub_exp_neg_pos {μ : ℝ} (hμ : 0 < μ) : 0 < 1 - Real.exp (-μ) := by
  have h : Real.exp (-μ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hμ)
  linarith

lemma zeroTruncatedPoissonMass_nonneg {μ : ℝ} (hμ : 0 < μ) (k : ℕ) :
    0 ≤ zeroTruncatedPoissonMass μ k := by
  by_cases hk : k = 0
  · simp [hk]
  · rw [zeroTruncatedPoissonMass_of_ne_zero hk]
    exact div_nonneg (poissonMass_nonneg hμ.le _) (one_sub_exp_neg_pos hμ).le

lemma zeroTruncatedPoissonMass_pos {μ : ℝ} (hμ : 0 < μ) {k : ℕ} (hk : k ≠ 0) :
    0 < zeroTruncatedPoissonMass μ k := by
  rw [zeroTruncatedPoissonMass_of_ne_zero hk]
  exact div_pos (poissonMass_pos hμ _) (one_sub_exp_neg_pos hμ)

/-- The ordinary Poisson masses sum to one for every real mean parameter. -/
theorem tsum_poissonMass (μ : ℝ) : ∑' k : ℕ, poissonMass μ k = 1 := by
  calc
    ∑' k : ℕ, poissonMass μ k =
        (∑' k : ℕ, μ ^ k / (k.factorial : ℝ)) * Real.exp (-μ) := by
      exact tsum_mul_right
    _ = Real.exp μ * Real.exp (-μ) := by rw [← exp_eq_tsum_pow_div_factorial]
    _ = 1 := by rw [← Real.exp_add]; simp

lemma summable_zeroTruncatedPoissonMass (μ : ℝ) :
    Summable (zeroTruncatedPoissonMass μ) := by
  have hg : Summable (fun k : ℕ => poissonMass μ k / (1 - Real.exp (-μ))) :=
    (summable_poissonMass μ).div_const _
  apply hg.congr_cofinite
  filter_upwards [Filter.eventually_cofinite_ne 0] with k hk
  exact (zeroTruncatedPoissonMass_of_ne_zero hk).symm

lemma tsum_poissonMass_succ (μ : ℝ) :
    ∑' k : ℕ, poissonMass μ (k + 1) = 1 - Real.exp (-μ) := by
  have h := (summable_poissonMass μ).tsum_eq_zero_add
  rw [tsum_poissonMass, poissonMass_zero] at h
  linarith

/-- Normalization of the zero-truncated mass on its full natural-number support. -/
theorem tsum_zeroTruncatedPoissonMass {μ : ℝ} (hμ : 0 < μ) :
    ∑' k : ℕ, zeroTruncatedPoissonMass μ k = 1 := by
  calc
    ∑' k : ℕ, zeroTruncatedPoissonMass μ k =
        zeroTruncatedPoissonMass μ 0 +
          ∑' k : ℕ, zeroTruncatedPoissonMass μ (k + 1) :=
      (summable_zeroTruncatedPoissonMass μ).tsum_eq_zero_add
    _ = ∑' k : ℕ, poissonMass μ (k + 1) / (1 - Real.exp (-μ)) := by
      simp only [zeroTruncatedPoissonMass_zero, zero_add]
      apply tsum_congr
      intro k
      exact zeroTruncatedPoissonMass_of_ne_zero (Nat.succ_ne_zero k)
    _ = (∑' k : ℕ, poissonMass μ (k + 1)) / (1 - Real.exp (-μ)) := tsum_div_const
    _ = (1 - Real.exp (-μ)) / (1 - Real.exp (-μ)) := by rw [tsum_poissonMass_succ]
    _ = 1 := div_self (one_sub_exp_neg_pos hμ).ne'

lemma finiteProductLikelihood_nonneg {ι : Type*} (s : Finset ι)
    {lambda duration : ℝ} (hlambda : 0 < lambda) (hduration : 0 < duration)
    (observations : ι → ℕ) : 0 ≤ finiteProductLikelihood s lambda duration observations := by
  exact Finset.prod_nonneg fun i _ =>
    zeroTruncatedPoissonMass_nonneg (mul_pos hlambda hduration) _

lemma finiteProductLikelihood_pos {ι : Type*} (s : Finset ι)
    {lambda duration : ℝ} (hlambda : 0 < lambda) (hduration : 0 < duration)
    {observations : ι → ℕ} (hobs : ∀ i ∈ s, observations i ≠ 0) :
    0 < finiteProductLikelihood s lambda duration observations := by
  exact Finset.prod_pos fun i hi =>
    zeroTruncatedPoissonMass_pos (mul_pos hlambda hduration) (hobs i hi)

/-- Concrete nonvacuity: one positive count gives the printed conditional mass. -/
example : zeroTruncatedPoissonMass 1 1 =
    (Real.exp (-1)) / (1 - Real.exp (-1)) := by
  norm_num [zeroTruncatedPoissonMass, poissonMass]

/-- Concrete nonvacuity: the product over a singleton is the single mass. -/
example (observations : Fin 1 → ℕ) :
    finiteProductLikelihood Finset.univ 2 3 observations =
      zeroTruncatedPoissonMass (2 * 3) (observations 0) := by
  simp [finiteProductLikelihood]

end

end GeoLean.Statistics.TRiPSPoisson
