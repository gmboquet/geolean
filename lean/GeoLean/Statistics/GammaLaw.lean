import GeoLean.Statistics.ContinuousRankedProbabilityScore
import Mathlib.Probability.Distributions.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Gamma laws with shape and rate

Multiplying the density by the variate raises its shape by one.
This gives ordinary, truncated, and second moments for a positive rate.
-/

namespace GeoLean.Statistics.GammaLaw

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

abbrev law := gammaMeasure
abbrev density := gammaPDFReal

theorem probability (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    IsProbabilityMeasure (law a r) :=
  isProbabilityMeasure_gammaMeasure ha hr

instance law_noAtoms (a r : ℝ) : NoAtoms (law a r) :=
  MeasureTheory.noAtoms_withDensity _

private theorem density_measurable (a r : ℝ) : Measurable (gammaPDF a r) :=
  (measurable_gammaPDFReal a r).ennreal_ofReal

private theorem density_finite (a r : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a r x < ⊤ :=
  ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

theorem density_integrable (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (density a r) := by
  have hi := integrable_toReal_of_lintegral_ne_top (density_measurable a r).aemeasurable
    (by rw [lintegral_gammaPDF_eq_one ha hr]; exact ENNReal.one_ne_top)
  simpa only [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _)] using hi

theorem integrable_iff_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (g : ℝ → ℝ) :
    Integrable g (law a r) ↔ Integrable (fun x => density a r x * g x) := by
  simpa only [law, gammaMeasure, gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _),
    smul_eq_mul] using integrable_withDensity_iff_integrable_smul'
      (g := g) (density_measurable a r) (density_finite a r)

theorem setIntegral_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    (g : ℝ → ℝ) {s : Set ℝ} (hs : MeasurableSet s) :
    (∫ x in s, g x ∂law a r) = ∫ x in s, density a r x * g x := by
  change (∫ x in s, g x ∂volume.withDensity (gammaPDF a r)) = _
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (density_measurable a r)
    (ae_of_all _ (fun x => ENNReal.ofReal_lt_top (r := density a r x))) g hs]
  simp_rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha hr _), smul_eq_mul]

theorem integral_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (g : ℝ → ℝ) :
    (∫ x, g x ∂law a r) = ∫ x, density a r x * g x := by
  have h := setIntegral_density a r ha hr g MeasurableSet.univ
  rwa [setIntegral_univ, setIntegral_univ] at h

theorem integral_density_eq_one (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ x, density a r x) = 1 := by
  letI := probability a r ha hr
  have h := integral_density a r ha hr (fun _ => 1)
  simpa using h.symm

private theorem cdf_eq_setIntegral_density (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    cdf (law a r) y = ∫ x in Iic y, density a r x := by
  have h := setIntegral_density a r ha hr (fun _ => 1) (measurableSet_Iic (a := y))
  rwa [setIntegral_const, smul_eq_mul, mul_one, show (law a r).real (Iic y) = cdf (law a r) y from rfl,
    (by simp only [mul_one] : (∫ x in Iic y, density a r x * 1) = ∫ x in Iic y, density a r x)] at h

theorem cdf_of_nonpos (a r : ℝ) (ha : 0 < a) (hr : 0 < r) {y : ℝ} (hy : y ≤ 0) :
    cdf (law a r) y = 0 := by
  rw [cdf_eq_setIntegral_density a r ha hr, ← setIntegral_congr_set (Iio_ae_eq_Iic (μ := volume))]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => by
    simp [density, gammaPDFReal, not_le.mpr (hx.trans_le hy)]

theorem cdf_pos (a r : ℝ) (ha : 0 < a) (hr : 0 < r) {y : ℝ} (hy : 0 < y) :
    0 < cdf (law a r) y := by
  rw [cdf_eq_setIntegral_density a r ha hr]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (gammaPDFReal_nonneg ha hr)) (density_integrable a r ha hr).integrableOn).mpr
  have hs : Ioo 0 y ⊆ Function.support (density a r) ∩ Iic y := fun x hx =>
    ⟨(gammaPDFReal_pos ha hr hx.1).ne', hx.2.le⟩
  have hv : 0 < volume (Ioo 0 y) := by simpa [Real.volume_Ioo] using hy
  exact hv.trans_le (measure_mono hs)

private theorem cdf_eq_intervalIntegral (a r : ℝ) (ha : 0 < a) (hr : 0 < r)
    {y : ℝ} (hy : 0 ≤ y) :
    cdf (law a r) y = ∫ x in 0..y, density a r x := by
  have h := density_integrable a r ha hr
  have hd : Disjoint (Iio (0 : ℝ)) (Icc 0 y) :=
    disjoint_left.mpr fun _ hx hq => (not_lt_of_ge hq.1) hx
  have hz : (∫ x in Iio (0 : ℝ), density a r x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by simp [density, gammaPDFReal, (mem_Iio.mp hx).not_ge])
  rw [cdf_eq_setIntegral_density a r ha hr, ← Iio_union_Icc_eq_Iic hy,
    setIntegral_union hd measurableSet_Icc h.integrableOn h.integrableOn, hz, zero_add, intervalIntegral.integral_of_le hy,
    setIntegral_congr_set (Ioc_ae_eq_Icc (μ := volume))]

theorem density_eq_unit_rate (a r : ℝ) (hr : 0 < r) (x : ℝ) :
    density a r x = r * density a 1 (r * x) := by
  by_cases hx : 0 ≤ x
  · simp only [density, gammaPDFReal, if_pos hx, if_pos (mul_nonneg hr.le hx), Real.one_rpow,
      Real.mul_rpow hr.le hx, one_mul, Real.rpow_sub_one hr.ne']
    field_simp [hr.ne']
  · have hrx : ¬ 0 ≤ r * x := not_le.mpr (mul_neg_of_pos_of_neg hr (lt_of_not_ge hx))
    simp [density, gammaPDFReal, hx, hrx]

theorem cdf_eq_unit_rate (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    cdf (law a r) y = cdf (law a 1) (r * y) := by
  by_cases hy : 0 ≤ y
  · rw [cdf_eq_intervalIntegral a r ha hr hy,
      cdf_eq_intervalIntegral a 1 ha one_pos (mul_nonneg hr.le hy)]
    have h : density a r = fun x => r * density a 1 (r * x) := funext (density_eq_unit_rate a r hr)
    rw [h, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero]
  · have hyn := (lt_of_not_ge hy).le
    rw [cdf_of_nonpos a r ha hr hyn, cdf_of_nonpos a 1 ha one_pos (mul_nonpos_of_nonneg_of_nonpos hr.le hyn)]

theorem density_first_moment (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    density a r x * x = (a / r) * density (a + 1) r x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · simp [density, gammaPDFReal, not_le.mpr hx]
  · subst x
    simp [density, gammaPDFReal, Real.zero_rpow ha.ne']
  · simp only [density, gammaPDFReal, if_pos hx.le, Real.rpow_add_one hr.ne',
      Real.Gamma_add_one ha.ne', add_sub_cancel_right, Real.rpow_sub_one hx.ne']
    field_simp [hr.ne', hx.ne', ha.ne', (Real.Gamma_pos_of_pos ha).ne']

theorem integrable_id (a r : ℝ) (ha : 0 < a) (hr : 0 < r) : Integrable id (law a r) := by
  apply (integrable_iff_density a r ha hr id).mpr
  simpa only [id_eq, density_first_moment a r ha hr] using
    (density_integrable (a + 1) r (by linarith) hr).const_mul (a / r)

theorem lower_first_moment (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (y : ℝ) :
    (∫ x in Iic y, x ∂law a r) = (a / r) * cdf (law (a + 1) r) y := by
  have ha' : 0 < a + 1 := by linarith
  rw [setIntegral_density a r ha hr (fun x => x) measurableSet_Iic]
  simp only [density_first_moment a r ha hr, integral_const_mul]
  have h := setIntegral_density (a + 1) r ha' hr (fun _ => 1) (measurableSet_Iic (a := y))
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [mul_one] at h
  rw [← h]
  rfl

theorem first_moment (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x ∂law a r) = a / r := by
  rw [integral_density a r ha hr (fun x => x)]
  simp only [density_first_moment a r ha hr, integral_const_mul,
    integral_density_eq_one (a + 1) r (by linarith) hr, mul_one]

theorem density_second_moment (a r : ℝ) (ha : 0 < a) (hr : 0 < r) (x : ℝ) :
    density a r x * x ^ 2 = (a * (a + 1) / r ^ 2) * density (a + 2) r x := by
  calc
    _ = (density a r x * x) * x := by ring
    _ = (a / r) * (density (a + 1) r x * x) := by rw [density_first_moment a r ha hr]; ring
    _ = _ := by
      rw [density_first_moment (a + 1) r (by linarith) hr, show a + 1 + 1 = a + 2 by ring]
      ring

theorem integrable_sq (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    Integrable (fun x : ℝ => x ^ 2) (law a r) := by
  apply (integrable_iff_density a r ha hr (fun x => x ^ 2)).mpr
  simpa only [density_second_moment a r ha hr] using
    (density_integrable (a + 2) r (by linarith) hr).const_mul (a * (a + 1) / r ^ 2)

theorem second_moment (a r : ℝ) (ha : 0 < a) (hr : 0 < r) :
    (∫ x, x ^ 2 ∂law a r) = a * (a + 1) / r ^ 2 := by
  rw [integral_density a r ha hr (fun x => x ^ 2)]
  simp only [density_second_moment a r ha hr, integral_const_mul,
    integral_density_eq_one (a + 2) r (by linarith) hr, mul_one]

/-- The shape-rate parameters in the mean-variance convention of gamma EMOS. -/
theorem moments_from_mean_variance (m v : ℝ) (hm : 0 < m) (hv : 0 < v) :
    let F := law (m ^ 2 / v) (m / v)
    (∫ x, x ∂F) = m ∧ (∫ x, (x - m) ^ 2 ∂F) = v := by
  dsimp only
  let a := m ^ 2 / v
  let r := m / v
  have ha : 0 < a := by dsimp [a]; positivity
  have hr : 0 < r := div_pos hm hv
  letI := probability a r ha hr
  have hmean : (∫ x, x ∂law a r) = m := by
    rw [first_moment a r ha hr]
    dsimp [a, r]
    field_simp
  refine ⟨hmean, ?_⟩
  change (∫ x, (x - m) ^ 2 ∂law a r) = v
  have hi : Integrable (fun x : ℝ => x) (law a r) := integrable_id a r ha hr
  have hs := integrable_sq a r ha hr
  simp_rw [show ∀ x : ℝ, (x - m) ^ 2 = (x ^ 2 - 2 * m * x) + m ^ 2 by intro x; ring]
  have hmultip : Integrable (fun x => 2 * m * x) (law a r) := hi.const_mul _
  have hd : Integrable (fun x => x ^ 2 - 2 * m * x) (law a r) := hs.sub hmultip
  rw [integral_add hd (integrable_const _), integral_sub hs hmultip, integral_const_mul, hmean,
    integral_const, measureReal_univ_eq_one, one_smul, second_moment a r ha hr]
  dsimp [a, r]
  field_simp
  ring

end

end GeoLean.Statistics.GammaLaw
