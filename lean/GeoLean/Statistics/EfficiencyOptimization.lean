import GeoLean.Statistics.AffineForecastScores
import GeoLean.Statistics.PairedLeastSquares

/-!
# Component optimization for paired efficiency scores

The score bounds hold with correlation fixed. Attainment in a constrained
model family depends on whether the family can achieve the indicated ratios.
-/

namespace GeoLean.Statistics.EfficiencyOptimization

open GeoLean.Statistics.ForecastEfficiency
open GeoLean.Statistics.AffineForecastScores (affine mean_affine variance_affine scaledKge)
open GeoLean.Statistics.PairedLeastSquares (gradient)
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

omit [Nonempty Index] in
theorem pearson_abs_le_one (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    |pearson sim obs| ≤ 1 := by
  have hcov : covariance sim obs ^ 2 ≤ variance sim * variance obs :=
    Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun i => sim i - mean sim)
      (fun i => obs i - mean obs)
  have hsd : 0 < standardDeviation sim * standardDeviation obs :=
    mul_pos (Real.sqrt_pos.2 hs) (Real.sqrt_pos.2 ho)
  have hsdSquare : (standardDeviation sim * standardDeviation obs) ^ 2 =
      variance sim * variance obs := by
    rw [mul_pow, standardDeviation, standardDeviation, Real.sq_sqrt hs.le, Real.sq_sqrt ho.le]
  rw [pearson, abs_div, abs_of_pos hsd, div_le_one hsd]
  rw [← hsdSquare, ← sq_abs] at hcov
  exact le_of_sq_le_sq hcov hsd.le

theorem moments_of_affine_observations (sim obs : Index → ℝ) (gain shift : ℝ)
    (hg : 0 < gain) (hs : 0 < variance sim) (ho : 0 < variance obs) :
    standardDeviation (affine gain shift obs) = gain * standardDeviation obs ∧
      pearson sim (affine gain shift obs) = pearson sim obs := by
  have hsd : standardDeviation (affine gain shift obs) = gain * standardDeviation obs := by
    unfold standardDeviation
    rw [variance_affine, Real.sqrt_mul (sq_nonneg gain), Real.sqrt_sq hg.le]
  have hcov : covariance sim (affine gain shift obs) = gain * covariance sim obs := by
    rw [covariance, mean_affine, covariance, Finset.mul_expect]
    apply Finset.expect_congr rfl
    intro i _
    unfold affine
    ring
  refine ⟨hsd, ?_⟩
  rw [pearson, pearson, hcov, hsd]
  have hs' : 0 < standardDeviation sim := Real.sqrt_pos.2 hs
  have ho' : 0 < standardDeviation obs := Real.sqrt_pos.2 ho
  field_simp [hs'.ne', ho'.ne', hg.ne']

def nseAt (correlation variability normalizedBias : ℝ) : ℝ :=
  2 * variability * correlation - variability ^ 2 - normalizedBias ^ 2

theorem nse_completed_square (r a b : ℝ) :
    nseAt r a b = r ^ 2 - (r - a) ^ 2 - b ^ 2 := by
  unfold nseAt
  ring

theorem nse_eq_nseAt (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    nse sim obs = nseAt (pearson sim obs) (standardDeviation sim / standardDeviation obs)
      ((mean sim - mean obs) / standardDeviation obs) := by
  have hs' : 0 < standardDeviation sim := Real.sqrt_pos.2 hs
  have ho' : 0 < standardDeviation obs := Real.sqrt_pos.2 ho
  have hsSquare : standardDeviation sim ^ 2 = variance sim := Real.sq_sqrt hs.le
  have hoSquare : standardDeviation obs ^ 2 = variance obs := Real.sq_sqrt ho.le
  rw [nse, mse_decomposition, ← hsSquare, ← hoSquare, pearson, nseAt]
  field_simp [hs'.ne', ho'.ne']
  ring

theorem nse_potential (r a b : ℝ) : nseAt r a b ≤ r ^ 2 := by
  rw [nse_completed_square]
  linarith [sq_nonneg (r - a), sq_nonneg b]

theorem nse_attains_potential_iff (r a b : ℝ) :
    nseAt r a b = r ^ 2 ↔ a = r ∧ b = 0 := by
  rw [nse_completed_square]
  constructor
  · intro h
    have ha : (r - a) ^ 2 = 0 := by linarith [sq_nonneg (r - a), sq_nonneg b]
    have hb : b ^ 2 = 0 := by linarith [sq_nonneg b, sq_nonneg (r - a)]
    exact ⟨(sub_eq_zero.mp (pow_eq_zero ha)).symm, pow_eq_zero hb⟩
  · rintro ⟨rfl, rfl⟩
    ring

theorem nse_mse_components (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    mse sim obs =
      2 * standardDeviation sim * standardDeviation obs * (1 - pearson sim obs) +
        (standardDeviation sim - standardDeviation obs) ^ 2 +
        (mean sim - mean obs) ^ 2 := by
  have hs' : 0 < standardDeviation sim := Real.sqrt_pos.2 hs
  have ho' : 0 < standardDeviation obs := Real.sqrt_pos.2 ho
  have hsSquare : standardDeviation sim ^ 2 = variance sim := Real.sq_sqrt hs.le
  have hoSquare : standardDeviation obs ^ 2 = variance obs := Real.sq_sqrt ho.le
  rw [mse_decomposition, ← hsSquare, ← hoSquare, pearson]
  field_simp [hs'.ne', ho'.ne']
  ring

/-- A positive total defines the component shares, including when some
individual components vanish. -/
theorem normalized_nonnegative_shares {Component : Type*} [Fintype Component]
    (terms : Component → ℝ) (hterms : ∀ i, 0 ≤ terms i)
    (htotal : 0 < ∑ i, terms i) :
    (∑ i, terms i / (∑ j, terms j)) = 1 ∧
      ∀ i, 0 ≤ terms i / (∑ j, terms j) := by
  exact ⟨by rw [← Finset.sum_div, div_self htotal.ne'],
    fun i => div_nonneg (hterms i) htotal.le⟩

theorem scaledKge_le_correlation_bound (sr sa sb r a b : ℝ) :
    scaledKge sr sa sb r a b ≤ 1 - |sr * (r - 1)| := by
  have h := Real.sqrt_le_sqrt (show (sr * (r - 1)) ^ 2 ≤
      (sr * (r - 1)) ^ 2 + (sa * (a - 1)) ^ 2 + (sb * (b - 1)) ^ 2 by
    linarith [sq_nonneg (sa * (a - 1)), sq_nonneg (sb * (b - 1))])
  rw [Real.sqrt_sq_eq_abs] at h
  exact sub_le_sub_left h 1

theorem scaledKge_attains_correlation_bound (sr sa sb r : ℝ) :
    scaledKge sr sa sb r 1 1 = 1 - |sr * (r - 1)| := by
  simp [scaledKge, Real.sqrt_sq_eq_abs]

theorem kge_potential (r a b : ℝ) (hr : r ≤ 1) :
    kgeComponents r a b ≤ r ∧ kgeComponents r 1 1 = r := by
  have hbound : 1 - |1 * (r - 1)| = r := by
    rw [one_mul, abs_of_nonpos (sub_nonpos.mpr hr)]
    ring
  have hle := scaledKge_le_correlation_bound 1 1 1 r a b
  have heq := scaledKge_attains_correlation_bound 1 1 1 r
  rw [hbound] at hle heq
  simpa only [scaledKge, kgeComponents, one_mul] using And.intro hle heq

theorem scaledKge_strictly_improves_of_squared_deviations (sr sa sb r a b r' a' b' : ℝ)
    (hr : (sr * (r - 1)) ^ 2 ≤ (sr * (r' - 1)) ^ 2)
    (ha : (sa * (a - 1)) ^ 2 ≤ (sa * (a' - 1)) ^ 2)
    (hb : (sb * (b - 1)) ^ 2 ≤ (sb * (b' - 1)) ^ 2)
    (hstrict : (sr * (r - 1)) ^ 2 < (sr * (r' - 1)) ^ 2 ∨
      (sa * (a - 1)) ^ 2 < (sa * (a' - 1)) ^ 2 ∨
      (sb * (b - 1)) ^ 2 < (sb * (b' - 1)) ^ 2) :
    scaledKge sr sa sb r' a' b' < scaledKge sr sa sb r a b := by
  unfold scaledKge
  apply sub_lt_sub_left
  apply Real.sqrt_lt_sqrt (by positivity)
  rcases hstrict with h | h | h <;> linarith

theorem gradient_eq_covariance_div_variance (x y : Index → ℝ) :
    gradient x y = covariance x y / variance x := by
  open PairedLeastSquares in
  have hcenter : (∑ i, centered x i) = 0 := sum_centered_predictor x
  open PairedLeastSquares in
  have hsum : (∑ i, centered x i * (y i - mean y)) = ∑ i, centered x i * y i := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hcenter, zero_mul, sub_zero]
  have hcard : (Fintype.card Index : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  unfold gradient CenteredLinearTrend.slope covariance variance CenteredLinearTrend.timeSquareSum
  simp only [Fintype.expect_eq_sum_div_card]
  change _ = ((∑ i, PairedLeastSquares.centered x i * (y i - mean y)) /
    (Fintype.card Index : ℝ)) / ((∑ i, PairedLeastSquares.centered x i ^ 2) / (Fintype.card Index : ℝ))
  rw [hsum, div_div_div_cancel_right₀ hcard]

theorem regression_gradients (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    let r := pearson sim obs
    let a := standardDeviation sim / standardDeviation obs
    gradient sim obs = r / a ∧ gradient obs sim = r * a ∧
      gradient sim obs * gradient obs sim = r ^ 2 := by
  have hs' : 0 < standardDeviation sim := Real.sqrt_pos.2 hs
  have ho' : 0 < standardDeviation obs := Real.sqrt_pos.2 ho
  have hsSquare : standardDeviation sim ^ 2 = variance sim := Real.sq_sqrt hs.le
  have hoSquare : standardDeviation obs ^ 2 = variance obs := Real.sq_sqrt ho.le
  have hcov : covariance obs sim = covariance sim obs := by
    unfold covariance
    apply Finset.expect_congr rfl
    intro i _
    exact mul_comm _ _
  dsimp only
  simp only [gradient_eq_covariance_div_variance, hcov, pearson, ← hsSquare, ← hoSquare]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hs'.ne', ho'.ne']

omit [Nonempty Index] in
theorem nse_orders_mse (sim₁ sim₂ obs : Index → ℝ) (ho : 0 < variance obs) :
    nse sim₁ obs ≤ nse sim₂ obs ↔ mse sim₂ obs ≤ mse sim₁ obs := by
  unfold nse
  rw [sub_le_sub_iff_left, div_le_div_iff_of_pos_right ho]

end GeoLean.Statistics.EfficiencyOptimization
