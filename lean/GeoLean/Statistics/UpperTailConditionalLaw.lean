import GeoLean.Statistics.ContinuousRankedProbabilityScore
import Mathlib.Probability.ConditionalProbability

/-!
# Conditioning on a scalar upper tail

Mathlib's conditional probability normalizes the restriction to the
strict upper tail. Its CDF vanishes below the cutoff and subtracts
the lower tail above it. All identities use the same normalizer.
-/

namespace GeoLean.Statistics.UpperTailConditionalLaw

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)
open scoped ENNReal

noncomputable section

theorem integral_cond_upper (F : Measure ℝ) (a : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂cond F (Ioi a)) = (F.real (Ioi a))⁻¹ * ∫ x in Ioi a, f x ∂F := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, Measure.real, smul_eq_mul]

theorem setIntegral_cond_upper (F : Measure ℝ) (a : ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) (f : ℝ → ℝ) :
    (∫ x in s, f x ∂cond F (Ioi a)) =
      (F.real (Ioi a))⁻¹ * ∫ x in s ∩ Ioi a, f x ∂F := by
  rw [ProbabilityTheory.cond, Measure.restrict_smul, Measure.restrict_restrict hs,
    integral_smul_measure, ENNReal.toReal_inv, Measure.real, smul_eq_mul]

theorem integrable_cond_upper (F : Measure ℝ) [IsFiniteMeasure F] (a : ℝ)
    (ha : F (Ioi a) ≠ 0) {f : ℝ → ℝ} (hf : Integrable f F) :
    Integrable f (cond F (Ioi a)) := by
  exact hf.restrict.smul_measure (by simp [ha])

theorem cdf_cond_upper (F : Measure ℝ) [IsFiniteMeasure F] (a y : ℝ) (hay : a ≤ y) :
    cdf (cond F (Ioi a)) y = (cdf F y - cdf F a) / F.real (Ioi a) := by
  have hd : Ioi a ∩ Iic y = Iic y \ Iic a := by ext x; simp [and_comm]
  rw [cdf, Measure.real, cond_apply measurableSet_Ioi, ENNReal.toReal_mul, ENNReal.toReal_inv, hd]
  change (F.real (Ioi a))⁻¹ * F.real (Iic y \ Iic a) = _
  rw [measureReal_diff (Iic_subset_Iic.mpr hay) measurableSet_Iic, cdf, cdf, div_eq_inv_mul]

theorem cdf_cond_upper_of_le (F : Measure ℝ) {a y : ℝ} (hy : y ≤ a) :
    cdf (cond F (Ioi a)) y = 0 := by
  have hd : Ioi a ∩ Iic y = ∅ := (Iic_disjoint_Ioi hy).symm.eq_bot
  simp [cdf, Measure.real, cond_apply measurableSet_Ioi, hd]

theorem noAtoms_cond_upper (F : Measure ℝ) [NoAtoms F] (a : ℝ) : NoAtoms (cond F (Ioi a)) :=
  ⟨fun x => cond_absolutelyContinuous (μ := F) (s := Ioi a) (measure_singleton x)⟩

/-- The conditioning denominator's inverse square is stable above one half. -/
theorem normalizer_inverse_square_error (q q' : ℝ) (hq : 1 / 2 ≤ q) (hq' : 1 / 2 ≤ q') :
    |(q' ^ 2)⁻¹ - (q ^ 2)⁻¹| ≤ 16 * |q' - q| := by
  have h0 : 0 < q := by linarith
  have h0' : 0 < q' := by linarith
  have hi : 0 ≤ q⁻¹ := inv_nonneg.mpr h0.le
  have hi' : 0 ≤ q'⁻¹ := inv_nonneg.mpr h0'.le
  have h2 : q⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ h0]; linarith
  have h2' : q'⁻¹ ≤ 2 := by rw [inv_eq_one_div, div_le_iff₀ h0']; linarith
  have he : (q' ^ 2)⁻¹ - (q ^ 2)⁻¹ = (q - q') * (q⁻¹ * q'⁻¹) * (q⁻¹ + q'⁻¹) := by
    field_simp
    ring
  rw [he, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg hi hi'),
    abs_of_nonneg (add_nonneg hi hi'), abs_sub_comm q q']
  have hmul : q⁻¹ * q'⁻¹ ≤ 4 := by
    have h := mul_le_mul h2 h2' hi' (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at h
    exact h
  have hadd : q⁻¹ + q'⁻¹ ≤ 4 := by linarith
  calc
    _ ≤ |q' - q| * 4 * 4 := by gcongr
    _ = _ := by ring

end

end GeoLean.Statistics.UpperTailConditionalLaw
