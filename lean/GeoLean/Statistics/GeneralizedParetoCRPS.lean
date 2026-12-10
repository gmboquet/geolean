import GeoLean.Statistics.GeneralizedParetoLaw
import GeoLean.Statistics.ScalarCRPSSurvival
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Generalized Pareto survival integrals and CRPS

In exponential coordinates, the Jacobian times the k-th survival power
is a scaled exponential with exponent shape minus k. This gives the
integrability threshold and the exact square-survival integral used by
the threshold form of CRPS.
-/

namespace GeoLean.Statistics.GeneralizedParetoCRPS

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf score threshold)
open GeneralizedParetoLaw (law coordinate rank)
open ScalarCRPSSurvival (survival)

noncomputable section

private theorem power_change (u σ ξ : ℝ) (hσ : 0 < σ) (k : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |σ * Real.exp (ξ * x)| • survival (law u σ ξ) (coordinate u σ ξ x) ^ k =
      σ * Real.exp ((ξ - (k : ℝ)) * x) := by
  rw [abs_of_nonneg (mul_nonneg hσ.le (Real.exp_pos _).le), survival,
    GeneralizedParetoLaw.cdf_at_coordinate u σ ξ x hσ, if_pos hx, sub_sub_cancel,
    smul_eq_mul, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
  congr 2
  ring

private theorem upper_survival_support (u σ ξ : ℝ) (hσ : 0 < σ) {k : ℕ} (hk : 0 < k) :
    let s := coordinate u σ ξ '' Ioi 0
    (fun x => survival (law u σ ξ) x ^ k) =ᵐ[volume.restrict (Ioi u)]
      s.indicator (fun x => survival (law u σ ξ) x ^ k) := by
  dsimp only
  filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi u) measurableSet_Ioi] with x hx
  by_cases h : 0 < 1 + ξ * (x - u) / σ
  · rw [indicator_of_mem (by rw [GeneralizedParetoLaw.support_image u σ ξ hσ]; exact ⟨hx, h⟩)]
  · have hn : x ∉ coordinate u σ ξ '' Ioi 0 := by
      rw [GeneralizedParetoLaw.support_image u σ ξ hσ]
      exact fun hh => h hh.2
    rw [indicator_of_notMem hn, survival,
      GeneralizedParetoLaw.cdf_of_above_support u σ ξ x hσ hx.le (le_of_not_gt h), sub_self,
      zero_pow hk.ne']

private theorem support_measurable (u σ ξ : ℝ) (hσ : 0 < σ) :
    MeasurableSet (coordinate u σ ξ '' Ioi 0) := by
  rw [GeneralizedParetoLaw.support_image u σ ξ hσ]
  have h : Measurable (fun y : ℝ => 1 + ξ * (y - u) / σ) := by fun_prop
  exact measurableSet_Ioi.inter (measurableSet_lt measurable_const h)

private theorem support_inter_upper (u σ ξ : ℝ) (hσ : 0 < σ) :
    (coordinate u σ ξ '' Ioi 0) ∩ Ioi u = coordinate u σ ξ '' Ioi 0 := by
  rw [GeneralizedParetoLaw.support_image u σ ξ hσ]
  exact inter_eq_left.mpr fun _ h => h.1

private theorem integrable_scaled_exp_upper_iff (σ a : ℝ) (hσ : 0 < σ) :
    IntegrableOn (fun x => σ * Real.exp (a * x)) (Ioi 0) ↔ a < 0 := by
  constructor
  · intro h
    by_contra! ha
    have hσi : IntegrableOn (fun _ : ℝ => σ) (Ioi 0) volume := by
      apply h.integrable.mono' aestronglyMeasurable_const
      filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs, abs_of_pos hσ]
      calc
        σ = σ * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.one_le_exp_iff.mpr (mul_nonneg ha hx.le)) hσ.le
    have hf := (integrableOn_const_iff (C := σ) (s := Ioi (0 : ℝ))).mp hσi
    simp [Real.volume_Ioi, hσ.ne'] at hf
  · intro ha
    exact (integrableOn_exp_mul_Ioi ha 0).const_mul σ

theorem integrable_survival_power_upper_iff (u σ ξ : ℝ) (hσ : 0 < σ) {k : ℕ} (hk : 0 < k) :
    IntegrableOn (fun x => survival (law u σ ξ) x ^ k) (Ioi u) ↔ ξ < (k : ℝ) := by
  let f : ℝ → ℝ := fun x => survival (law u σ ξ) x ^ k
  let s := coordinate u σ ξ '' Ioi 0
  have hs : MeasurableSet s := support_measurable u σ ξ hσ
  have hrestrict : IntegrableOn f (Ioi u) ↔ IntegrableOn f s := by
    change Integrable f (volume.restrict (Ioi u)) ↔ Integrable f (volume.restrict s)
    rw [integrable_congr (show f =ᵐ[volume.restrict (Ioi u)] s.indicator f from
      upper_survival_support u σ ξ hσ hk), integrable_indicator_iff hs]
    change Integrable f ((volume.restrict (Ioi u)).restrict s) ↔ _
    rw [Measure.restrict_restrict hs, support_inter_upper u σ ξ hσ]
  have hjac : IntegrableOn f s ↔ IntegrableOn
      (fun x => |σ * Real.exp (ξ * x)| • f (coordinate u σ ξ x)) (Ioi 0) :=
    integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (GeneralizedParetoLaw.coordinate_hasDerivAt u σ ξ x).hasDerivWithinAt)
      (GeneralizedParetoLaw.coordinate_strictMono u σ ξ hσ).injective.injOn f
  have he : (fun x => |σ * Real.exp (ξ * x)| • f (coordinate u σ ξ x)) =ᵐ[
      volume.restrict (Ioi (0 : ℝ))] (fun x => σ * Real.exp ((ξ - (k : ℝ)) * x)) := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioi (0 : ℝ)) measurableSet_Ioi] with x hx
    exact power_change u σ ξ hσ k hx.le
  exact hrestrict.trans (hjac.trans ((integrableOn_congr_fun_ae he).trans
    ((integrable_scaled_exp_upper_iff σ (ξ - (k : ℝ)) hσ).trans sub_neg)))

theorem integrable_threshold_loss_iff (u σ ξ y : ℝ) (hσ : 0 < σ) :
    Integrable (fun x => (cdf (law u σ ξ) x - threshold y x) ^ 2) ↔ ξ < 2 := by
  rw [ScalarCRPSSurvival.integrable_threshold_loss_iff (u := u) _
    (fun x hx => GeneralizedParetoLaw.cdf_of_le_threshold u σ ξ x hσ hx.le),
    integrable_survival_power_upper_iff u σ ξ hσ (k := 2) (by norm_num)]
  norm_num

theorem integral_survival_power_upper (u σ ξ : ℝ) (hσ : 0 < σ) {k : ℕ}
    (hk : 0 < k) (hξ : ξ < (k : ℝ)) :
    (∫ x in Ioi u, survival (law u σ ξ) x ^ k) = σ / ((k : ℝ) - ξ) := by
  have hs := support_measurable u σ ξ hσ
  rw [integral_congr_ae (upper_survival_support u σ ξ hσ hk), integral_indicator hs,
    Measure.restrict_restrict hs, support_inter_upper u σ ξ hσ,
    integral_image_eq_integral_abs_deriv_smul (f' := fun x => σ * Real.exp (ξ * x))
      measurableSet_Ioi
      (fun x _ => (GeneralizedParetoLaw.coordinate_hasDerivAt u σ ξ x).hasDerivWithinAt)
      (GeneralizedParetoLaw.coordinate_strictMono u σ ξ hσ).injective.injOn]
  calc
    _ = ∫ x in Ioi 0, σ * Real.exp ((ξ - (k : ℝ)) * x) :=
      setIntegral_congr_fun measurableSet_Ioi (fun x hx => power_change u σ ξ hσ k hx.le)
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi (sub_neg.mpr hξ)]
      have he : ξ - (k : ℝ) = -((k : ℝ) - ξ) := by ring
      simp only [mul_zero, Real.exp_zero, he, div_neg]
      ring

/-- Integral of exponential decay over a finite interval, including zero decay. -/
def decaySegment (b t : ℝ) : ℝ := if b = 0 then t else (1 - Real.exp (-b * t)) / b

private theorem integral_exp_segment (b t : ℝ) (ht : 0 ≤ t) :
    (∫ x in Ioc (0 : ℝ) t, Real.exp (-b * x)) = decaySegment b t := by
  rw [← intervalIntegral.integral_of_le ht]
  by_cases hb : b = 0
  · simp [hb, decaySegment]
  · have hder (x : ℝ) : HasDerivAt (fun z => Real.exp (-b * z) / (-b)) (Real.exp (-b * x)) x := by
      have hd := ((((hasDerivAt_id x).const_mul (-b)).exp).div_const (-b))
      convert hd using 1
      simp only [id_eq, mul_one]
      field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hder x) (by
      apply Continuous.intervalIntegrable
      fun_prop), decaySegment, if_neg hb]
    simp only [mul_zero, Real.exp_zero]
    ring

theorem integral_survival_power_segment (u σ ξ : ℝ) (hσ : 0 < σ) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioc u (coordinate u σ ξ t), survival (law u σ ξ) x ^ k) =
      σ * decaySegment ((k : ℝ) - ξ) t := by
  rw [← GeneralizedParetoLaw.coordinate_image_Ioc u σ ξ t hσ,
    integral_image_eq_integral_abs_deriv_smul (f' := fun x => σ * Real.exp (ξ * x)) measurableSet_Ioc
      (fun x _ => (GeneralizedParetoLaw.coordinate_hasDerivAt u σ ξ x).hasDerivWithinAt)
      (GeneralizedParetoLaw.coordinate_strictMono u σ ξ hσ).injective.injOn]
  calc
    _ = ∫ x in Ioc 0 t, σ * Real.exp ((ξ - (k : ℝ)) * x) :=
      setIntegral_congr_fun measurableSet_Ioc (fun x hx => power_change u σ ξ hσ k hx.1.le)
    _ = _ := by
      simp_rw [show ξ - (k : ℝ) = -((k : ℝ) - ξ) by ring]
      rw [integral_const_mul, integral_exp_segment _ _ ht]

theorem score_at_coordinate (u σ ξ : ℝ) (hσ : 0 < σ) (hξ : ξ < 2) {t : ℝ} (ht : 0 ≤ t) :
    score (law u σ ξ) (coordinate u σ ξ t) =
      coordinate u σ ξ t - u - 2 * σ * decaySegment (1 - ξ) t + σ / (2 - ξ) := by
  have hcut : u ≤ coordinate u σ ξ t := by
    simpa only [GeneralizedParetoLaw.coordinate_zero] using
      (GeneralizedParetoLaw.coordinate_strictMono u σ ξ hσ).monotone ht
  have hs := (integrable_survival_power_upper_iff u σ ξ hσ (k := 2) (by norm_num)).mpr
    (by exact_mod_cast hξ)
  have hseg : (∫ x in Ioc u (coordinate u σ ξ t), survival (law u σ ξ) x) =
      σ * decaySegment (1 - ξ) t := by
    simpa using integral_survival_power_segment u σ ξ hσ 1 ht
  rw [ScalarCRPSSurvival.score_of_threshold_le _
    (fun x hx => GeneralizedParetoLaw.cdf_of_le_threshold u σ ξ x hσ hx.le) hcut hs, hseg,
    integral_survival_power_upper u σ ξ hσ (k := 2) (by norm_num) (by exact_mod_cast hξ)]
  push_cast
  ring

theorem score_below_threshold (u σ ξ y : ℝ) (hσ : 0 < σ) (hξ : ξ < 2) (hy : y ≤ u) :
    score (law u σ ξ) y = u - y + σ / (2 - ξ) := by
  have hs := (integrable_survival_power_upper_iff u σ ξ hσ (k := 2) (by norm_num)).mpr
    (by exact_mod_cast hξ)
  rw [ScalarCRPSSurvival.score_of_le_threshold _
    (fun x hx => GeneralizedParetoLaw.cdf_of_le_threshold u σ ξ x hσ hx.le) hy hs,
    integral_survival_power_upper u σ ξ hσ (k := 2) (by norm_num) (by exact_mod_cast hξ)]
  norm_num

/-- Exact omitted square-survival area when the upper integral is cut off at an exponential rank. -/
theorem square_survival_remainder (u σ ξ : ℝ) (hσ : 0 < σ) (hξ : ξ < 2) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x in Ioi (coordinate u σ ξ t), survival (law u σ ξ) x ^ 2) =
      σ / (2 - ξ) * Real.exp (-(2 - ξ) * t) := by
  have hcut : u ≤ coordinate u σ ξ t := by
    simpa only [GeneralizedParetoLaw.coordinate_zero] using
      (GeneralizedParetoLaw.coordinate_strictMono u σ ξ hσ).monotone ht
  have hs := (integrable_survival_power_upper_iff u σ ξ hσ (k := 2) (by norm_num)).mpr
    (by exact_mod_cast hξ)
  have he := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hs.mono_set Ioc_subset_Ioi_self) (hs.mono_set (fun x hx => hcut.trans_lt hx))
  rw [Ioc_union_Ioi_eq_Ioi hcut,
    integral_survival_power_upper u σ ξ hσ (k := 2) (by norm_num) (by exact_mod_cast hξ),
    integral_survival_power_segment u σ ξ hσ 2 ht] at he
  have hp : 2 - ξ ≠ 0 := (sub_pos.mpr hξ).ne'
  simp only [Nat.cast_ofNat, decaySegment, if_neg hp] at he
  rw [show σ * ((1 - Real.exp (-(2 - ξ) * t)) / (2 - ξ)) =
      σ / (2 - ξ) - σ / (2 - ξ) * Real.exp (-(2 - ξ) * t) by ring] at he
  linarith only [he]

theorem score_above_support (u σ ξ y : ℝ) (hσ : 0 < σ) (hy : u ≤ y)
    (hp : 1 + ξ * (y - u) / σ ≤ 0) :
    score (law u σ ξ) y = y - u - 2 * σ / (1 - ξ) + σ / (2 - ξ) := by
  have hξ : ξ < 0 := by
    contrapose! hp
    have h := div_nonneg (mul_nonneg hp (sub_nonneg.mpr hy)) hσ.le
    linarith
  have htail : (∫ x in Ioi y, survival (law u σ ξ) x) = 0 := by
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hle : 1 + ξ * (x - u) / σ ≤ 0 := by
      have h := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonpos_left (sub_le_sub_right hx.le u) hξ.le) hσ.le
      linarith
    rw [survival, GeneralizedParetoLaw.cdf_of_above_support u σ ξ x hσ (hy.trans hx.le) hle, sub_self]
  have hξ' : ξ < 2 := by linarith
  have hi := (integrable_survival_power_upper_iff u σ ξ hσ (k := 1) (by norm_num)).mpr
    (by push_cast; linarith)
  have hi' : IntegrableOn (survival (law u σ ξ)) (Ioi u) := by simpa only [pow_one] using hi
  have hseg := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi'.mono_set (s := Ioc u y) Ioc_subset_Ioi_self) (hi'.mono_set (fun x hx => hy.trans_lt hx))
  have hone : (∫ x in Ioi u, survival (law u σ ξ) x) = σ / (1 - ξ) := by
    simpa using integral_survival_power_upper u σ ξ hσ (k := 1) (by norm_num) (by push_cast; linarith)
  rw [Ioc_union_Ioi_eq_Ioi hy, htail, add_zero, hone] at hseg
  have hs := (integrable_survival_power_upper_iff u σ ξ hσ (k := 2) (by norm_num)).mpr
    (by exact_mod_cast hξ')
  rw [ScalarCRPSSurvival.score_of_threshold_le _
    (fun x hx => GeneralizedParetoLaw.cdf_of_le_threshold u σ ξ x hσ hx.le) hy hs, ← hseg,
    integral_survival_power_upper u σ ξ hσ (k := 2) (by norm_num) (by exact_mod_cast hξ')]
  push_cast
  ring

end

end GeoLean.Statistics.GeneralizedParetoCRPS
