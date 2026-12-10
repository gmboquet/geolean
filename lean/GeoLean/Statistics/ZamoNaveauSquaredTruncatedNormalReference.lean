import GeoLean.Statistics.SquaredTruncatedGaussianCRPS
import GeoLean.Statistics.ZamoNaveauTruncatedNormalReference

/-!
# The square-root-truncated-normal row of Zamo and Naveau (2018), Table 1

Hemri et al. (2014), corrected on 30 July 2015, Eq. (10), evaluate CRPS on
the original scale after a truncated Gaussian model on the square-root
scale. The corrected expression contains the factor w multiplying the
standard normal density in the first observation term.
-/

namespace GeoLean.Statistics.ZamoNaveauSquaredTruncatedNormalReference

open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score)
open TruncatedGaussianLaw (tail)
open scoped NNReal

noncomputable section

private abbrev Φ (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x
private abbrev φ (x : ℝ) : ℝ := gaussianPDFReal 0 1 x

/-- Hemri et al. Eq. (10), in the corrected version of record. -/
def correctedReference (m : ℝ) (σ : ℝ≥0) (y : ℝ) : ℝ :=
  let q := Φ (-m / (σ : ℝ))
  let p := 1 - q
  let w := (√y - m) / (σ : ℝ)
  (σ : ℝ) / p ^ 2 * ((σ : ℝ) - 2 * m / √Real.pi) -
    2 * (σ : ℝ) ^ 2 * (w ^ 2 / 2 - ((w ^ 2 - 1) * Φ w + w * φ w) / p + q * w ^ 2 / p) -
    2 * (σ : ℝ) * m * (w - 2 * (w * Φ w + φ w) / p + 2 * q * w / p) +
    q * (σ : ℝ) ^ 2 / p ^ 2 * (-(φ (-m / (σ : ℝ)) ^ 2) / q +
      q * (m ^ 2 / (σ : ℝ) ^ 2 - 1)) +
    2 * (σ : ℝ) * m / (p ^ 2 * √Real.pi) * Φ (-(√2 * m) / (σ : ℝ)) -
    m ^ 2 * q ^ 2 / p ^ 2

/-- Regrouped Eq. (10) using the conditional CDF and the positive-tail overlap. -/
def compactReference (m : ℝ) (σ : ℝ≥0) (y : ℝ) : ℝ :=
  let q := Φ (-m / (σ : ℝ))
  let p := 1 - q
  let w := (√y - m) / (σ : ℝ)
  (y - (m ^ 2 + (σ : ℝ) ^ 2)) * (2 * ((Φ w - q) / p) - 1) +
    2 * (σ : ℝ) * (√y + m) * φ w / p -
    (2 * (σ : ℝ) * m / √Real.pi * Φ (√2 * m / (σ : ℝ)) +
      (σ : ℝ) ^ 2 * φ (-m / (σ : ℝ)) ^ 2) / p ^ 2

private theorem standard_cdf_reflection (z : ℝ) : Φ (-z) = 1 - Φ z := by
  have h := TruncatedGaussianLaw.tail_eq_reflected_cdf 0 1 one_ne_zero z
  rw [neg_zero, tail, ← Set.compl_Iic, MeasureTheory.measureReal_compl measurableSet_Iic,
    MeasureTheory.measureReal_univ_eq_one, ← cdf] at h
  exact h.symm

private theorem normalizer_eq (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    tail m (σ ^ 2) 0 = 1 - Φ (-m / (σ : ℝ)) := by
  rw [ZamoNaveauTruncatedNormalReference.normalizer_eq_standard_cdf m σ hσ,
    neg_div, standard_cdf_reflection, sub_sub_cancel]

private theorem density_eq_standard (m x : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    gaussianPDFReal m (σ ^ 2) x = φ ((x - m) / (σ : ℝ)) / (σ : ℝ) := by
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have h := gaussianPDFReal_inv_mul (μ := 0) (v := 1) hs.ne' (x - m)
  have hv : (⟨(σ : ℝ) ^ 2, sq_nonneg _⟩ : ℝ≥0) = σ ^ 2 := NNReal.eq rfl
  rw [hv, mul_one, mul_zero, abs_of_pos hs, ← div_eq_inv_mul, gaussianPDFReal_sub, zero_add] at h
  change gaussianPDFReal m (σ ^ 2) x = gaussianPDFReal 0 1 ((x - m) / (σ : ℝ)) / (σ : ℝ)
  rw [h, mul_comm, mul_div_cancel_right₀ _ hs.ne']

private theorem tail_half_variance (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    tail m (σ ^ 2 / 2) 0 = Φ (√2 * m / (σ : ℝ)) := by
  have hv : σ ^ 2 / 2 ≠ 0 := div_ne_zero (pow_ne_zero _ hσ.ne') (by norm_num)
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  rw [TruncatedGaussianLaw.tail_eq_reflected_cdf m _ hv,
    GaussianTruncatedMoments.cdf_eq_standard (-m) _ _ hv, neg_zero, zero_sub, neg_neg]
  congr 1
  push_cast
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hs.le]
  field_simp

private theorem scaled_density_overlap (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) :
    2 * (σ : ℝ) ^ 2 * SquaredTruncatedGaussianCRPS.densityOverlap m 0 (σ ^ 2) =
      2 * (σ : ℝ) * m / √Real.pi * Φ (√2 * m / (σ : ℝ)) +
        (σ : ℝ) ^ 2 * φ (-m / (σ : ℝ)) ^ 2 := by
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  let e := Real.exp (-(m / (σ : ℝ)) ^ 2)
  have hf : gaussianPDFReal m (σ ^ 2 / 2) 0 = e / (√Real.pi * (σ : ℝ)) := by
    simp only [gaussianPDFReal_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat, zero_sub, neg_sq]
    have hroot : 2 * Real.pi * ((σ : ℝ) ^ 2 / 2) = Real.pi * (σ : ℝ) ^ 2 := by ring
    have hex : -m ^ 2 / (2 * ((σ : ℝ) ^ 2 / 2)) = -(m / (σ : ℝ)) ^ 2 := by ring
    rw [hroot, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hs.le, hex]
    unfold e
    ring
  have hφ : φ (-m / (σ : ℝ)) ^ 2 = e / (2 * Real.pi) := by
    have hex : 2 * (-(-m / (σ : ℝ)) ^ 2 / 2) = -(m / (σ : ℝ)) ^ 2 := by ring
    simp only [φ, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, mul_pow, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi), ← Real.exp_nat_mul, Nat.cast_ofNat]
    rw [hex]
    unfold e
    ring
  rw [SquaredTruncatedGaussianCRPS.densityOverlap, tail_half_variance m σ hσ, hf, hφ,
    NNReal.coe_pow, Real.sqrt_mul Real.pi_nonneg, Real.sqrt_sq hs.le]
  rw [← Real.sq_sqrt Real.pi_nonneg, Real.sqrt_sq hp.le]
  field_simp

theorem score_eq_compact_reference (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ) {y : ℝ} (hy : 0 ≤ y) :
    score (SquaredTruncatedGaussianLaw.law m (σ ^ 2) 0) y = compactReference m σ y := by
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ.ne'
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hC (x : ℝ) : cdf (gaussianReal m (σ ^ 2)) x = Φ ((x - m) / (σ : ℝ)) := by
    rw [GaussianTruncatedMoments.cdf_eq_standard m _ _ hv, NNReal.coe_pow, Real.sqrt_sq hs.le]
  rw [SquaredTruncatedGaussianCRPS.score_of_cutoff_sq_le m _ hv le_rfl (by simpa using hy),
    TruncatedGaussianLaw.cdf_of_cutoff_le m _ (Real.sqrt_nonneg y), hC, hC,
    density_eq_standard m (√y) σ hσ, NNReal.coe_pow, scaled_density_overlap m σ hσ,
    normalizer_eq m σ hσ, zero_sub, compactReference]
  field_simp

private theorem compact_eq_corrected_reference (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ)
    {y : ℝ} (hy : 0 ≤ y) :
    compactReference m σ y = correctedReference m σ y := by
  let q := Φ (-m / (σ : ℝ))
  let p := 1 - q
  let w := (√y - m) / (σ : ℝ)
  have hs : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hv : σ ^ 2 ≠ 0 := pow_ne_zero _ hσ.ne'
  have hq : q ≠ 0 := by
    change cdf (gaussianReal 0 1) (-m / (σ : ℝ)) ≠ 0
    rw [← ZamoNaveauTruncatedNormalReference.normalizer_eq_standard_cdf (-m) σ hσ]
    exact (TruncatedGaussianLaw.tail_pos (-m) _ hv 0).ne'
  have hp : p ≠ 0 := by
    change 1 - Φ (-m / (σ : ℝ)) ≠ 0
    rw [← normalizer_eq m σ hσ]
    exact (TruncatedGaussianLaw.tail_pos m _ hv 0).ne'
  have hb : √y = m + (σ : ℝ) * w := by
    dsimp only [w]
    field_simp
    ring
  have he : y = (m + (σ : ℝ) * w) ^ 2 := by rw [← hb, Real.sq_sqrt hy]
  change (y - (m ^ 2 + (σ : ℝ) ^ 2)) * (2 * ((Φ w - q) / p) - 1) +
      2 * (σ : ℝ) * (√y + m) * φ w / p -
      (2 * (σ : ℝ) * m / √Real.pi * Φ (√2 * m / (σ : ℝ)) +
        (σ : ℝ) ^ 2 * φ (-m / (σ : ℝ)) ^ 2) / p ^ 2 = _
  change _ = (σ : ℝ) / p ^ 2 * ((σ : ℝ) - 2 * m / √Real.pi) -
      2 * (σ : ℝ) ^ 2 * (w ^ 2 / 2 - ((w ^ 2 - 1) * Φ w + w * φ w) / p + q * w ^ 2 / p) -
      2 * (σ : ℝ) * m * (w - 2 * (w * Φ w + φ w) / p + 2 * q * w / p) +
      q * (σ : ℝ) ^ 2 / p ^ 2 * (-(φ (-m / (σ : ℝ)) ^ 2) / q +
        q * (m ^ 2 / (σ : ℝ) ^ 2 - 1)) +
      2 * (σ : ℝ) * m / (p ^ 2 * √Real.pi) * Φ (-(√2 * m) / (σ : ℝ)) -
      m ^ 2 * q ^ 2 / p ^ 2
  rw [he]
  rw [show √((m + (σ : ℝ) * w) ^ 2) = m + (σ : ℝ) * w by
    exact Real.sqrt_sq (by rw [← hb]; exact Real.sqrt_nonneg y)]
  simp only [neg_div, standard_cdf_reflection (√2 * m / (σ : ℝ))]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hp, hq, hs.ne', hpi]
  simp only [p]
  ring

theorem table_one_squared_truncated_normal_reference (m : ℝ) (σ : ℝ≥0) (hσ : 0 < σ)
    {y : ℝ} (hy : 0 ≤ y) :
    score (SquaredTruncatedGaussianLaw.law m (σ ^ 2) 0) y = correctedReference m σ y :=
  (score_eq_compact_reference m σ hσ hy).trans (compact_eq_corrected_reference m σ hσ hy)

/-- At zero the squared standard half-normal score is exactly `1 - 2/π`. -/
theorem unit_reference_at_zero :
    score (SquaredTruncatedGaussianLaw.law 0 1 0) 0 = 1 - 2 / Real.pi := by
  have hc : Φ 0 = 1 / 2 := by
    have h := standard_cdf_reflection 0
    rw [neg_zero] at h
    linarith only [h]
  have hp : φ 0 ^ 2 = (2 * Real.pi)⁻¹ := by
    have hf : φ 0 = (√(2 * Real.pi))⁻¹ := by simp [φ, gaussianPDFReal_def]
    rw [hf, inv_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  rw [show (SquaredTruncatedGaussianLaw.law 0 1 0) =
      SquaredTruncatedGaussianLaw.law 0 ((1 : ℝ≥0) ^ 2) 0 by simp,
    score_eq_compact_reference 0 1 (by norm_num) le_rfl]
  norm_num [compactReference, hc, hp]
  ring

end

end GeoLean.Statistics.ZamoNaveauSquaredTruncatedNormalReference
