import GeoLean.Statistics.ContinuousRankedProbabilityScore
import Mathlib.Probability.Distributions.Beta

/-!
# Beta laws and their first moments

Weighting a beta density by the observation increases its first shape
parameter by one. This gives the ordinary and truncated first moments.
-/

namespace GeoLean.Statistics.BetaLaw

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

abbrev law := betaMeasure
abbrev density := betaPDFReal

theorem probability (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityMeasure (law a b) :=
  isProbabilityMeasureBeta ha hb

instance law_noAtoms (a b : ℝ) : NoAtoms (law a b) :=
  MeasureTheory.noAtoms_withDensity _

theorem density_nonneg (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ density a b x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · exact (betaPDFReal_pos hx.1 hx.2 ha hb).le
  · simp [betaPDFReal, show ¬ (0 < x ∧ x < 1) from hx]

theorem density_integrable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (density a b) := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  have hi := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (by rw [lintegral_betaPDF_eq_one ha hb]; exact ENNReal.one_ne_top)
  simpa only [betaPDF, ENNReal.toReal_ofReal (density_nonneg a b ha hb _)] using hi

theorem setIntegral_density (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (g : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in s, g x ∂law a b) = ∫ x in s, density a b x * g x := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  change (∫ x in s, g x ∂volume.withDensity (betaPDF a b)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hm
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top (r := density a b x))) _ hs]
  simp_rw [betaPDF, ENNReal.toReal_ofReal (density_nonneg a b ha hb _), smul_eq_mul]

theorem integral_density (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (g : ℝ → ℝ) :
    (∫ x, g x ∂law a b) = ∫ x, density a b x * g x := by
  have h := setIntegral_density a b ha hb g MeasurableSet.univ
  rwa [setIntegral_univ, setIntegral_univ] at h

theorem ae_support (a b : ℝ) : ∀ᵐ x ∂law a b, x ∈ Ioo (0 : ℝ) 1 := by
  have hm : Measurable (betaPDF a b) := (measurable_betaPDFReal a b).ennreal_ofReal
  apply (ae_withDensity_iff hm).2
  filter_upwards with x hx
  by_contra h
  exact hx (by simp [betaPDF_eq, show ¬ (0 < x ∧ x < 1) from h])

theorem integrable_id (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Integrable id (law a b) := by
  letI := probability a b ha hb
  apply (integrable_const (1 : ℝ)).mono' measurable_id.aestronglyMeasurable
  filter_upwards [ae_support a b] with x hx
  simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hx.1] using hx.2.le

theorem beta_shift_left (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    beta (a + 1) b = (a / (a + b)) * beta a b := by
  unfold beta
  rw [show a + 1 + b = a + b + 1 by ring, Real.Gamma_add_one ha.ne',
    Real.Gamma_add_one (add_pos ha hb).ne']
  have hg := (Real.Gamma_pos_of_pos (add_pos ha hb)).ne'
  field_simp

theorem density_first_moment (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    density a b x * x = (a / (a + b)) * density (a + 1) b x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) 1
  · have hm := div_pos ha (add_pos ha hb)
    have hx' : 0 < x ∧ x < 1 := hx
    simp only [density, betaPDFReal, if_pos hx']
    rw [beta_shift_left a b ha hb,
      add_sub_cancel_right, Real.rpow_sub_one hx.1.ne']
    field_simp [hx.1.ne', (beta_pos ha hb).ne', hm.ne']
  · simp [betaPDFReal, show ¬ (0 < x ∧ x < 1) from hx]

theorem lower_first_moment (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    (∫ x in Iic y, x ∂law a b) = (a / (a + b)) * cdf (law (a + 1) b) y := by
  have hpa : 0 < a + 1 := by linarith
  rw [setIntegral_density a b ha hb (fun x => x) measurableSet_Iic]
  simp only [density_first_moment a b ha hb, integral_const_mul]
  have h := setIntegral_density (a + 1) b hpa hb (fun _ => 1) (measurableSet_Iic (a := y))
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  rw [← h]
  rfl

theorem first_moment (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x, x ∂law a b) = a / (a + b) := by
  have hpa : 0 < a + 1 := by linarith
  letI := probability (a + 1) b hpa hb
  rw [integral_density a b ha hb (fun x => x)]
  simp only [density_first_moment a b ha hb, integral_const_mul]
  have h := integral_density (a + 1) b hpa hb (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, integral_const, measureReal_univ_eq_one, one_smul, mul_one]

theorem integrable_sq (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2) (law a b) := by
  letI := probability a b ha hb
  apply (integrable_const (1 : ℝ)).mono' (by fun_prop)
  filter_upwards [ae_support a b] with x hx
  have hx2 : x ^ 2 ≤ 1 := by
    nlinarith [mul_pos hx.1 (sub_pos.mpr hx.2)]
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), abs_one] using hx2

theorem beta_shift_left_two (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    beta (a + 2) b = (a * (a + 1) / ((a + b) * (a + b + 1))) * beta a b := by
  rw [show a + 2 = (a + 1) + 1 by ring,
    beta_shift_left (a + 1) b (by linarith) hb, beta_shift_left a b ha hb]
  have h₁ : a + b ≠ 0 := (add_pos ha hb).ne'
  have h₂ : a + 1 + b ≠ 0 := by positivity
  have h₃ : a + b + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem density_times_square (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    density a b x * x ^ 2 =
      (a * (a + 1) / ((a + b) * (a + b + 1))) * density (a + 2) b x := by
  calc
    density a b x * x ^ 2 = (density a b x * x) * x := by ring
    _ = (a / (a + b)) * density (a + 1) b x * x := by
      rw [density_first_moment a b ha hb]
    _ = (a / (a + b)) * (density (a + 1) b x * x) := by ring
    _ = (a / (a + b)) *
        ((a + 1) / (a + 1 + b) * density ((a + 1) + 1) b x) := by
      rw [density_first_moment (a + 1) b (by linarith) hb]
    _ = (a * (a + 1) / ((a + b) * (a + b + 1))) * density (a + 2) b x := by
      rw [show (a + 1) + 1 = a + 2 by ring]
      have h₁ : a + b ≠ 0 := (add_pos ha hb).ne'
      have h₂ : a + 1 + b ≠ 0 := by positivity
      have h₃ : a + b + 1 ≠ 0 := by positivity
      field_simp
      ring

theorem lower_second_moment (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (y : ℝ) :
    (∫ x in Iic y, x ^ 2 ∂law a b) =
      (a * (a + 1) / ((a + b) * (a + b + 1))) * cdf (law (a + 2) b) y := by
  have hpa : 0 < a + 2 := by linarith
  rw [setIntegral_density a b ha hb (fun x => x ^ 2) measurableSet_Iic]
  simp only [density_times_square a b ha hb, integral_const_mul]
  have h := setIntegral_density (a + 2) b hpa hb (fun _ => 1) (measurableSet_Iic (a := y))
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  rw [← h]
  rfl

theorem second_moment (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (∫ x, x ^ 2 ∂law a b) = a * (a + 1) / ((a + b) * (a + b + 1)) := by
  have hpa : 0 < a + 2 := by linarith
  letI := probability (a + 2) b hpa hb
  rw [integral_density a b ha hb (fun x => x ^ 2)]
  simp only [density_times_square a b ha hb, integral_const_mul]
  have h := integral_density (a + 2) b hpa hb (fun _ => 1)
  simp only [mul_one] at h
  rw [← h, integral_const, measureReal_univ_eq_one, one_smul, mul_one]

end

end GeoLean.Statistics.BetaLaw
