import GeoLean.Statistics.LognormalCRPS
import GeoLean.Statistics.GaussianTruncatedMoments

/-!
# The lognormal row of Zamo and Naveau (2018), Table 1

Baran and Lerch (2015), Section 3.5, give the standard normal CDF form
for this scalar score. The formula at a positive observation contains
a logarithm. A separate theorem supplies its continuous value at zero.
-/

namespace GeoLean.Statistics.ZamoNaveauLognormalReference

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open LognormalLaw (law)
open scoped NNReal ENNReal Topology

noncomputable section

/-- The positive-observation formula in Baran and Lerch, Section 3.5. -/
def positiveReference (m : ℝ) (σ : ℝ≥0) (y : ℝ) : ℝ :=
  let z := (Real.log y - m) / (σ : ℝ)
  y * (2 * cdf (gaussianReal 0 1) z - 1) -
    2 * Real.exp (m + (σ : ℝ) ^ 2 / 2) *
      (cdf (gaussianReal 0 1) (z - (σ : ℝ)) +
        cdf (gaussianReal 0 1) ((σ : ℝ) / √2) - 1)

/-- The continuous extension of the cited expression to zero wind speed. -/
def zeroReference (m : ℝ) (σ : ℝ≥0) : ℝ :=
  2 * Real.exp (m + (σ : ℝ) ^ 2 / 2) * (1 - cdf (gaussianReal 0 1) ((σ : ℝ) / √2))

/-- The exponentiated Gaussian has the positive-speed density in the cited source. -/
theorem table_one_lognormal_reference_density (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    law m (σ ^ 2) = volume.withDensity ((Ioi 0).indicator (fun y =>
      ENNReal.ofReal (gaussianPDFReal 0 1 ((Real.log y - m) / (σ : ℝ)) / (y * (σ : ℝ))))) := by
  rw [LognormalLaw.law_eq_withDensity _ _ (pow_ne_zero _ hσ.ne')]
  congr 1
  funext y
  by_cases hy : 0 < y
  · rw [LognormalLaw.density_eq_standard_of_pos m σ hσ hy, indicator_of_mem (show y ∈ Ioi 0 from hy)]
  · simp [LognormalLaw.density, hy]

/-- The moment-to-parameter transformation in Baran and Lerch, Section 3.2. -/
theorem table_one_lognormal_reference_parameters (m : ℝ) (σ : ℝ≥0) :
    let E := ∫ y, y ∂law m (σ ^ 2)
    let V := variance id (law m (σ ^ 2))
    Real.log (E ^ 2 / √(V + E ^ 2)) = m ∧ √(Real.log (1 + V / E ^ 2)) = (σ : ℝ) := by
  have h := LognormalLaw.first_variance_recover_log_parameters m (σ ^ 2)
  simpa only [NNReal.coe_pow, Real.sqrt_sq (NNReal.coe_nonneg σ)] using h

private theorem ordering_cdf_eq (σ : ℝ≥0) (hσ : 0 < σ) :
    cdf (gaussianReal (-((σ : ℝ) ^ 2)) (σ ^ 2 + σ ^ 2)) 0 =
      cdf (gaussianReal 0 1) ((σ : ℝ) / √2) := by
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hv : σ ^ 2 + σ ^ 2 ≠ 0 := ne_of_gt (by positivity)
  rw [GaussianTruncatedMoments.cdf_eq_standard _ _ _ hv]
  congr 1
  push_cast
  rw [zero_sub, neg_neg, ← two_mul, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2),
    Real.sqrt_sq hs.le]
  field_simp

theorem table_one_lognormal_reference (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    score (law m (σ ^ 2)) y = positiveReference m σ y := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ.ne'
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  rw [LognormalCRPS.score_of_pos _ _ hv hy, GaussianTruncatedMoments.cdf_eq_standard m _ _ hv,
    GaussianTruncatedMoments.cdf_eq_standard (m + ((σ ^ 2 : ℝ≥0) : ℝ)) _ _ hv, positiveReference]
  push_cast
  rw [Real.sqrt_sq hs.le, ordering_cdf_eq σ hσ]
  have h : (Real.log y - (m + (σ : ℝ) ^ 2)) / (σ : ℝ) =
      (Real.log y - m) / (σ : ℝ) - (σ : ℝ) := by
    field_simp
    ring
  rw [h]

theorem table_one_lognormal_reference_at_zero (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    score (law m (σ ^ 2)) 0 = zeroReference m σ := by
  rw [LognormalCRPS.score_of_nonpos _ _ (pow_ne_zero _ hσ.ne') le_rfl]
  push_cast
  rw [ordering_cdf_eq σ hσ, sub_zero, zeroReference]

theorem positive_reference_tendsto_zero (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    Filter.Tendsto (positiveReference m σ) (𝓝[Set.Ioi 0] 0) (𝓝 (zeroReference m σ)) := by
  rw [← table_one_lognormal_reference_at_zero m σ hσ]
  have h := (LognormalCRPS.score_lipschitz m (σ ^ 2)).continuous.continuousAt (x := 0)
  have ht : Filter.Tendsto (score (law m (σ ^ 2))) (𝓝[Set.Ioi 0] 0)
      (𝓝 (score (law m (σ ^ 2)) 0)) := h.continuousWithinAt
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact table_one_lognormal_reference m σ hσ hy

/-- Exact error bound for using the zero-speed score at a small positive speed. -/
theorem zero_reference_error (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) {y : ℝ} (hy : 0 < y) :
    |positiveReference m σ y - zeroReference m σ| ≤ y := by
  have h := (LognormalCRPS.score_lipschitz m (σ ^ 2)).dist_le_mul y 0
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul, sub_zero, abs_of_nonneg hy.le,
    table_one_lognormal_reference m σ hσ hy, table_one_lognormal_reference_at_zero m σ hσ] using h

end

end GeoLean.Statistics.ZamoNaveauLognormalReference
