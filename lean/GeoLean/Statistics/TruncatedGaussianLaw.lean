import GeoLean.Statistics.GaussianTruncatedMoments
import GeoLean.Statistics.UpperTailConditionalLaw
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Gaussian law conditioned to exceed a cutoff

The density and first moments have the upper-tail mass as their
normalizer. Reflection transfers that mass to an ordinary Gaussian CDF.
All laws in the positive-variance regime are atomless.
-/

namespace GeoLean.Statistics.TruncatedGaussianLaw

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)
open scoped NNReal ENNReal

noncomputable section

/-- A Gaussian upper-tail probability. -/
def tail (m : ℝ) (v : ℝ≥0) (a : ℝ) : ℝ := (gaussianReal m v).real (Ioi a)

def law (m : ℝ) (v : ℝ≥0) (a : ℝ) : Measure ℝ := cond (gaussianReal m v) (Ioi a)

theorem measure_tail_ne_zero (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    gaussianReal m v (Ioi a) ≠ 0 := by
  intro hz
  have h := gaussianReal_absolutelyContinuous' m hv hz
  exact (Measure.measure_Ioi_pos (volume : Measure ℝ) a).ne' h

theorem tail_pos (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    0 < tail m v a :=
  ENNReal.toReal_pos (measure_tail_ne_zero m v hv a) (measure_ne_top _ _)

theorem tail_eq_reflected_cdf (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    tail m v a = cdf (gaussianReal (-m) v) (-a) := by
  letI := noAtoms_gaussianReal (μ := m) hv
  have hpre : (fun x : ℝ => -x) ⁻¹' Iic (-a) = Ici a := by
    ext x
    simp
  rw [tail, cdf, ← gaussianReal_map_neg, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic, hpre,
    measure_congr Ioi_ae_eq_Ici]

theorem law_probability (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    IsProbabilityMeasure (law m v a) :=
  cond_isProbabilityMeasure (measure_tail_ne_zero m v hv a)

theorem law_noAtoms (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    NoAtoms (law m v a) := by
  letI := noAtoms_gaussianReal (μ := m) hv
  exact UpperTailConditionalLaw.noAtoms_cond_upper _ a

theorem law_real_apply (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) (s : Set ℝ) :
    (law m v a).real s = (tail m v a)⁻¹ * ∫ x in s ∩ Ioi a, gaussianPDFReal m v x := by
  rw [law, Measure.real, cond_apply measurableSet_Ioi, ENNReal.toReal_mul, ENNReal.toReal_inv,
    inter_comm (Ioi a) s, gaussianReal_apply_eq_integral m hv (s ∩ Ioi a),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg m v))]
  rfl

theorem integrable_id (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    Integrable id (law m v a) :=
  UpperTailConditionalLaw.integrable_cond_upper _ a (measure_tail_ne_zero m v hv a)
    ((memLp_id_gaussianReal 1).integrable le_rfl)

theorem cdf_of_cutoff_le (m : ℝ) (v : ℝ≥0) {a y : ℝ} (hy : a ≤ y) :
    cdf (law m v a) y = (cdf (gaussianReal m v) y - cdf (gaussianReal m v) a) / tail m v a :=
  UpperTailConditionalLaw.cdf_cond_upper _ a y hy

theorem cdf_of_le_cutoff (m : ℝ) (v : ℝ≥0) {a y : ℝ} (hy : y ≤ a) :
    cdf (law m v a) y = 0 :=
  UpperTailConditionalLaw.cdf_cond_upper_of_le _ hy

theorem centered_gaussian_upper (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (y : ℝ) :
    (∫ x in Ioi y, (x - m) ∂gaussianReal m v) = (v : ℝ) * gaussianPDFReal m v y := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have ht := integral_add_compl (s := Iic y) measurableSet_Iic (hi.sub (integrable_const m))
  simp only [Pi.sub_apply] at ht
  rw [compl_Iic, GaussianTruncatedMoments.centered_lower_first_moment m y v hv,
    integral_sub hi (integrable_const m), integral_id_gaussianReal, integral_const,
    measureReal_univ_eq_one, one_smul, sub_self] at ht
  linarith only [ht]

theorem centered_first_moment (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) (a : ℝ) :
    (∫ x, (x - m) ∂law m v a) = (v : ℝ) * gaussianPDFReal m v a / tail m v a := by
  rw [law, UpperTailConditionalLaw.integral_cond_upper, centered_gaussian_upper m v hv]
  rw [tail, div_eq_inv_mul]

theorem centered_lower_first_moment (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {a y : ℝ} (hy : a ≤ y) :
    (∫ x in Iic y, (x - m) ∂law m v a) =
      (v : ℝ) * (gaussianPDFReal m v a - gaussianPDFReal m v y) / tail m v a := by
  have hi : Integrable (fun x : ℝ => x) (gaussianReal m v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hd : Iic y ∩ Ioi a = Iic y \ Iic a := by ext x; simp [and_comm]
  have hc : IntegrableOn (fun x : ℝ => x - m) (Iic y) (gaussianReal m v) :=
    (hi.sub (integrable_const m)).integrableOn
  rw [law, UpperTailConditionalLaw.setIntegral_cond_upper _ _ measurableSet_Iic, hd,
    integral_diff measurableSet_Iic hc (Iic_subset_Iic.mpr hy),
    GaussianTruncatedMoments.centered_lower_first_moment m y v hv,
    GaussianTruncatedMoments.centered_lower_first_moment m a v hv]
  change (tail m v a)⁻¹ * _ = _
  ring

theorem centered_upper_first_moment (m : ℝ) (v : ℝ≥0) (hv : v ≠ 0) {a y : ℝ} (hy : a ≤ y) :
    (∫ x in Ioi y, (x - m) ∂law m v a) =
      (v : ℝ) * gaussianPDFReal m v y / tail m v a := by
  have h : Ioi y ∩ Ioi a = Ioi y := inter_eq_left.mpr (fun _ hx => hy.trans_lt hx)
  rw [law, UpperTailConditionalLaw.setIntegral_cond_upper _ _ measurableSet_Ioi, h,
    centered_gaussian_upper m v hv]
  rw [tail, div_eq_inv_mul]

theorem centered_lower_first_moment_of_le (m : ℝ) (v : ℝ≥0) {a y : ℝ} (hy : y ≤ a) :
    (∫ x in Iic y, (x - m) ∂law m v a) = 0 := by
  have h : Iic y ∩ Ioi a = ∅ := (Iic_disjoint_Ioi hy).eq_bot
  rw [law, UpperTailConditionalLaw.setIntegral_cond_upper _ _ measurableSet_Iic, h,
    setIntegral_empty, mul_zero]

end

end GeoLean.Statistics.TruncatedGaussianLaw
