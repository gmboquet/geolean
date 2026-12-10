import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Positive fractional powers as Laplace integrals

For (0<q<1), the function (x^q) on (x ≥ 0) is the integral of
(1-e^{-t x}) against a positive multiple of (t^{-q-1},dt) on
the positive half-line.
-/

namespace GeoLean.Statistics.LaplacePower

open MeasureTheory Set

noncomputable section

def integrand (q t x : ℝ) : ℝ :=
  t ^ (-q - 1) * (1 - Real.exp (-(t * x)))

def normalizer (q : ℝ) : ℝ :=
  ∫ t in Ioi (0 : ℝ), integrand q t 1

theorem integrand_nonnegative (q : ℝ) {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) :
    0 ≤ integrand q t x :=
  mul_nonneg (Real.rpow_nonneg ht _)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hx))))

private theorem integrand_le_weight (q t x : ℝ) (ht : 0 < t) :
    integrand q t x ≤ t ^ (-q - 1) := by
  unfold integrand
  exact mul_le_of_le_one_right (Real.rpow_nonneg ht.le _) (by linarith [Real.exp_pos (-(t * x))])

private theorem integrand_le_near (q t x : ℝ) (ht : 0 < t) :
    integrand q t x ≤ x * t ^ (-q) := by
  calc
    integrand q t x ≤ t ^ (-q - 1) * (t * x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(t * x))])
        (Real.rpow_nonneg ht.le _)
    _ = x * t ^ (-q) := by
      rw [Real.rpow_sub_one ht.ne']
      field_simp

theorem integrable (q : ℝ) (hq : q ∈ Ioo 0 1) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => integrand q t x) (Ioi 0) := by
  have hm : Measurable (fun t => integrand q t x) := by unfold integrand; fun_prop
  have hnear : IntegrableOn (fun t => integrand q t x) (Ioo 0 1) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (-q)) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith [hq.2])
    refine (h.const_mul x).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [Real.norm_of_nonneg (integrand_nonnegative q ht.1.le hx)]
    exact integrand_le_near q t x ht.1
  have hfar : IntegrableOn (fun t => integrand q t x) (Ioi 1) := by
    have h : IntegrableOn (fun t : ℝ => t ^ (-q - 1)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith [hq.1]) zero_lt_one
    refine h.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := zero_lt_one.trans ht
    rw [Real.norm_of_nonneg (integrand_nonnegative q ht'.le hx)]
    exact integrand_le_weight q t x ht'
  have hnear' : IntegrableOn (fun t => integrand q t x) (Ioc 0 1) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one, integrableOn_union]
  exact ⟨hnear', hfar⟩

theorem normalizer_positive (q : ℝ) (hq : q ∈ Ioo 0 1) : 0 < normalizer q := by
  have h : ∀ t ∈ Ioi (0 : ℝ), 0 < integrand q t 1 := by
    intro t ht
    apply mul_pos (Real.rpow_pos_of_pos ht _)
    simp only [mul_one, sub_pos, Real.exp_lt_one_iff, neg_lt_zero]
    exact ht
  unfold normalizer
  apply (integral_pos_iff_support_of_nonneg_ae ?_ (integrable q hq zero_le_one)).2
  · have hs : Ioi (0 : ℝ) ⊆ Function.support (fun t => integrand q t 1) :=
      fun t ht => (h t ht).ne'
    rw [Measure.restrict_apply (measurableSet_support (by unfold integrand; fun_prop))]
    rw [inter_eq_right.mpr hs]
    have hopen : IsOpen (Ioi (0 : ℝ)) := isOpen_Ioi
    exact hopen.measure_pos volume (nonempty_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using (h t ht).le

theorem integral_eq_power (q : ℝ) {x : ℝ} (hx : 0 ≤ x) (hq : 0 < q) :
    (∫ t in Ioi (0 : ℝ), integrand q t x) = normalizer q * x ^ q := by
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp [integrand, Real.zero_rpow hq.ne']
  have h (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      integrand q t x = x ^ (q + 1) * integrand q (x * t) 1 := by
    have he : x ^ (q + 1) * x ^ (-q - 1) = 1 := by
      rw [← Real.rpow_add hx', show q + 1 + (-q - 1) = 0 by ring, Real.rpow_zero]
    simp only [integrand, mul_one, Real.mul_rpow hx ht.le, mul_comm t x]
    rw [← mul_assoc, ← mul_assoc, he, one_mul]
  calc
    (∫ t in Ioi (0 : ℝ), integrand q t x) =
        ∫ t in Ioi (0 : ℝ), x ^ (q + 1) * integrand q (x * t) 1 :=
      setIntegral_congr_fun measurableSet_Ioi h
    _ = x ^ (q + 1) * (x⁻¹ * normalizer q) := by
      rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => integrand q t 1) 0 hx']
      simp [normalizer, smul_eq_mul]
    _ = normalizer q * x ^ q := by
      rw [Real.rpow_add_one hx'.ne']
      field_simp

theorem negative_power_derivative_at_one (q : ℝ) (hq : 0 < q) :
    -(deriv (fun x : ℝ => x ^ q) 1) < 0 := by
  rw [Real.deriv_rpow_const (Or.inl one_ne_zero), Real.one_rpow, mul_one]
  exact neg_lt_zero.mpr hq

end

end GeoLean.Statistics.LaplacePower
