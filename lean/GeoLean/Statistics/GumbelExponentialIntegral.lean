import GeoLean.Statistics.GeneralizedExtremeValueLaw
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Logarithmic exponential moments and the negative exponential integral

On the negative axis, `expIntegral` is the ordinary convergent integral
`∫ t in Iic x, exp t / t`.  The logarithmic exponential moments are evaluated
from the derivative of Euler's Gamma integral at one and from integration by
parts.  These are the special-function identities needed by the Gumbel CRPS.
-/

namespace GeoLean.Statistics.GumbelExponentialIntegral

open MeasureTheory Set Filter
open ProbabilityTheory hiding cdf
open scoped Topology

noncomputable section

/-- The exponential integral on its negative, nonsingular branch. -/
def expIntegral (x : ℝ) : ℝ := ∫ t in Iic x, Real.exp t / t

private theorem abs_log_le_two_rpow_neg_add (x : ℝ) (hx : 0 < x) :
    |Real.log x| ≤ 2 * x ^ (-(1 / 2) : ℝ) + x := by
  have hu : Real.log x ≤ x :=
    (Real.log_le_sub_one_of_pos hx).trans (by linarith)
  have hl : -Real.log x ≤ 2 * x ^ (-(1 / 2) : ℝ) := by
    have h := Real.log_le_rpow_div (x := x⁻¹) (inv_nonneg.mpr hx.le) one_half_pos
    rw [Real.log_inv, Real.inv_rpow hx.le, ← Real.rpow_neg hx.le] at h
    calc
      -Real.log x ≤ x ^ (-(1 / 2) : ℝ) / (1 / 2) := by convert h using 2
      _ = 2 * x ^ (-(1 / 2) : ℝ) := by ring
  rw [abs_le]
  constructor <;> linarith [Real.rpow_pos_of_pos hx (-(1 / 2) : ℝ)]

private theorem integrableOn_log_exp :
    IntegrableOn (fun x : ℝ => Real.log x * Real.exp (-x)) (Ioi 0) := by
  have hhalf := Real.GammaIntegral_convergent (s := (1 / 2 : ℝ)) one_half_pos
  have htwo := Real.GammaIntegral_convergent (s := (2 : ℝ)) two_pos
  have hbound : IntegrableOn
      (fun x : ℝ => 2 * (Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1)) +
        Real.exp (-x) * x ^ ((2 : ℝ) - 1)) (Ioi 0) :=
    (hhalf.const_mul 2).add htwo
  apply hbound.mono'
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Real.continuousOn_log.mono
      (fun x hx => ne_of_gt (show 0 < x from hx))).mul continuousOn_id.neg.rexp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have habs := abs_log_le_two_rpow_neg_add x hx0
    calc
      ‖Real.log x * Real.exp (-x)‖ = |Real.log x| * Real.exp (-x) := by
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      _ ≤ (2 * x ^ (-(1 / 2) : ℝ) + x) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right habs (Real.exp_pos _).le
      _ = 2 * (Real.exp (-x) * x ^ ((1 / 2 : ℝ) - 1)) +
          Real.exp (-x) * x ^ ((2 : ℝ) - 1) := by
        rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by ring,
          show (2 : ℝ) - 1 = 1 by ring, Real.rpow_one]
        ring

private theorem integral_log_exp :
    (∫ x : ℝ in Ioi 0, Real.log x * Real.exp (-x)) =
      -Real.eulerMascheroniConstant := by
  have h := (Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by simp)).real_of_complex
  simp only [sub_self, Complex.cpow_zero, one_mul] at h
  have heq : (fun x : ℝ => (Complex.GammaIntegral (x : ℂ)).re) =ᶠ[𝓝 1] Real.Gamma := by
    filter_upwards [eventually_gt_nhds zero_lt_one] with x hx
    rw [← Complex.Gamma_eq_integral (by simpa using hx), Complex.Gamma_ofReal]
    rfl
  have hd := (h.congr_of_eventuallyEq heq.symm).deriv
  rw [Real.hasDerivAt_Gamma_one.deriv] at hd
  simpa only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re] using hd.symm

private theorem integrableOn_log_exp_two :
    IntegrableOn (fun x : ℝ => Real.log x * Real.exp (-(2 * x))) (Ioi 0) := by
  apply integrableOn_log_exp.norm.mono'
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (Real.continuousOn_log.mono
      (fun x hx => ne_of_gt (show 0 < x from hx))).mul
      (continuousOn_const.mul continuousOn_id).neg.rexp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hx
    have he : Real.exp (-(2 * x)) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    calc
      ‖Real.log x * Real.exp (-(2 * x))‖ = |Real.log x| * Real.exp (-(2 * x)) := by
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
      _ ≤ |Real.log x| * Real.exp (-x) :=
        mul_le_mul_of_nonneg_left he (abs_nonneg _)
      _ = ‖Real.log x * Real.exp (-x)‖ := by
        simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]

private theorem integral_log_exp_two :
    (∫ x : ℝ in Ioi 0, Real.log x * Real.exp (-(2 * x))) =
      -(Real.eulerMascheroniConstant + Real.log 2) / 2 := by
  have hc := integral_comp_mul_left_Ioi
    (fun x : ℝ => Real.log (x / 2) * Real.exp (-x)) 0 two_pos
  simp only [mul_zero, smul_eq_mul] at hc
  have hl : (∫ x : ℝ in Ioi 0, Real.log x * Real.exp (-(2 * x))) =
      2⁻¹ * ∫ x : ℝ in Ioi 0, Real.log (x / 2) * Real.exp (-x) := by
    rw [← hc]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only
    rw [show 2 * x / 2 = x by ring]
  have hs : (∫ x : ℝ in Ioi 0, Real.log (x / 2) * Real.exp (-x)) =
      -Real.eulerMascheroniConstant - Real.log 2 := by
    have he : (fun x : ℝ => Real.log (x / 2) * Real.exp (-x)) =ᵐ[volume.restrict (Ioi 0)]
        fun x => Real.log x * Real.exp (-x) - Real.log 2 * Real.exp (-x) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx0 : 0 < x := hx
      rw [Real.log_div hx0.ne' two_ne_zero]
      ring
    rw [integral_congr_ae he, integral_sub integrableOn_log_exp
      ((integrableOn_exp_neg_Ioi 0).const_mul _), integral_const_mul,
      integral_log_exp, integral_exp_neg_Ioi_zero, mul_one]
  rw [hl, hs]
  ring

private theorem integrable_unit_density_of_integrableOn {g : ℝ → ℝ}
    (hg : IntegrableOn (fun x => GammaLaw.density 1 1 x * g x) (Ioi 0)) :
    Integrable (fun x => GammaLaw.density 1 1 x * g x) := by
  rw [← integrableOn_univ, ← Iio_union_Ici (a := (0 : ℝ)), integrableOn_union]
  constructor
  · apply Integrable.congr integrableOn_zero
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    have hx0 : x < 0 := hx
    simp [GammaLaw.density, gammaPDFReal, not_le.mpr hx0]
  · exact hg.congr_set_ae Ioi_ae_eq_Ici.symm

private theorem integral_unit_density (g : ℝ → ℝ)
    (hg : IntegrableOn (fun x => GammaLaw.density 1 1 x * g x) (Ioi 0)) :
    (∫ x, GammaLaw.density 1 1 x * g x) = ∫ x in Ioi 0, GammaLaw.density 1 1 x * g x := by
  have hi := integrable_unit_density_of_integrableOn hg
  have hz : (∫ x in Iic (0 : ℝ), GammaLaw.density 1 1 x * g x) = 0 := by
    rw [← setIntegral_congr_set (Iio_ae_eq_Iic (μ := volume))]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    have hx0 : x < 0 := hx
    simp [GammaLaw.density, gammaPDFReal, not_le.mpr hx0]
  have hadd : (∫ x in Ioi (0 : ℝ), GammaLaw.density 1 1 x * g x) +
      (∫ x in Iic (0 : ℝ), GammaLaw.density 1 1 x * g x) =
        ∫ x, GammaLaw.density 1 1 x * g x := by
    simpa only [compl_Ioi] using
      (integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hi)
  rw [← hadd, hz, add_zero]

private theorem unit_density_log (x : ℝ) (hx : 0 < x) :
    GammaLaw.density 1 1 x * Real.log x = Real.log x * Real.exp (-x) := by
  simp [GammaLaw.density, gammaPDFReal, hx.le, mul_comm]

private theorem unit_density_log_exp (x : ℝ) (hx : 0 < x) :
    GammaLaw.density 1 1 x * (Real.log x * Real.exp (-x)) =
      Real.log x * Real.exp (-(2 * x)) := by
  simp only [GammaLaw.density, gammaPDFReal, if_pos hx.le, Real.Gamma_one,
    sub_self, Real.rpow_zero, mul_one, div_one]
  rw [show -(2 * x) = -x + -x by ring, Real.exp_add]
  ring

private theorem integrableOn_exp_div (t : ℝ) (ht : 0 < t) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) / x) (Ioi t) := by
  apply ((integrableOn_exp_neg_Ioi t).div_const t).mono'
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact continuousOn_id.neg.rexp.div continuousOn_id (fun x hx => (ht.trans hx).ne')
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := ht.trans hx
    simp only [norm_div, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le,
      abs_of_nonneg hx0.le]
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le ht hx.le

private theorem expIntegral_neg_eq_neg_tail (t : ℝ) :
    expIntegral (-t) = -(∫ x : ℝ in Ioi t, Real.exp (-x) / x) := by
  rw [expIntegral, ← integral_comp_neg_Ioi]
  simp only [div_neg, integral_neg]

private theorem upper_log_exp (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ in Ioi t, Real.log x * Real.exp (-x)) =
      Real.exp (-t) * Real.log t - expIntegral (-t) := by
  have hu : ∀ x ∈ Ioi t, HasDerivAt Real.log (1 / x) x := by
    intro x hx
    simpa only [one_div] using Real.hasDerivAt_log (ht.trans hx).ne'
  have hv : ∀ x ∈ Ioi t, HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-x)) x := by
    intro x hx
    convert (((hasDerivAt_id x).neg.exp).neg) using 1 <;> simp [id_eq]
  have hzero : Tendsto (Real.log * fun x : ℝ => -Real.exp (-x)) (𝓝[>] t)
      (𝓝 (-Real.exp (-t) * Real.log t)) := by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    change Tendsto (fun x : ℝ => Real.log x * -Real.exp (-x)) (𝓝 t)
      (𝓝 (-Real.exp (-t) * Real.log t))
    simpa only [Function.comp_apply, mul_comm] using
      (Real.continuousAt_log ht.ne').mul
        (Real.continuous_exp.continuousAt.comp continuousAt_neg).neg
  have hlog : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hx : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hprod := hlog.mul hx
  have hinfty : Tendsto (Real.log * fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by
    have heq : (fun x : ℝ => -(Real.log x / x * (x * Real.exp (-x)))) =ᶠ[atTop]
        (Real.log * fun x : ℝ => -Real.exp (-x)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      simp only [Pi.mul_apply]
      field_simp [hx.ne']
    simpa only [zero_mul, neg_zero] using hprod.neg.congr' heq
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul
    (a := t) (u := Real.log) (u' := fun x => 1 / x)
    (v := fun x : ℝ => -Real.exp (-x)) (v' := fun x => Real.exp (-x))
    (a' := -Real.exp (-t) * Real.log t) (b' := 0) hu hv
    (integrableOn_log_exp.mono_set (Ioi_subset_Ioi ht.le))
    (IntegrableOn.congr_fun (integrableOn_exp_div t ht).neg (fun x hx => by
      simp only [one_div, Pi.mul_apply, Pi.neg_apply]
      ring) measurableSet_Ioi) hzero hinfty
  have hneg : (∫ x in Ioi t, (1 / x) * (-Real.exp (-x))) =
      -(∫ x in Ioi t, Real.exp (-x) / x) := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    ring
  simp only [Pi.mul_apply] at hibp
  rw [hneg] at hibp
  rw [expIntegral_neg_eq_neg_tail]
  convert hibp using 1 <;> ring

/-- The logarithm is integrable under the unit exponential law. -/
theorem integrable_log_expMeasure : Integrable Real.log (expMeasure 1) := by
  apply (GammaLaw.integrable_iff_density 1 1 zero_lt_one zero_lt_one Real.log).mpr
  exact integrable_unit_density_of_integrableOn
    (integrableOn_log_exp.congr_fun
      (fun x hx => (unit_density_log x hx).symm) measurableSet_Ioi)

/-- The first logarithmic exponential moment is minus Euler's constant. -/
theorem integral_log_expMeasure :
    (∫ x : ℝ, Real.log x ∂expMeasure 1) = -Real.eulerMascheroniConstant := by
  change (∫ x : ℝ, Real.log x ∂GammaLaw.law 1 1) = _
  rw [GammaLaw.integral_density 1 1 zero_lt_one zero_lt_one,
    integral_unit_density _ (integrableOn_log_exp.congr_fun
      (fun x hx => (unit_density_log x hx).symm) measurableSet_Ioi)]
  rw [setIntegral_congr_fun measurableSet_Ioi unit_density_log, integral_log_exp]

/-- The exponential-weighted logarithm is integrable under the unit exponential law. -/
theorem integrable_log_mul_exp_expMeasure :
    Integrable (fun x : ℝ => Real.log x * Real.exp (-x)) (expMeasure 1) := by
  apply (GammaLaw.integrable_iff_density 1 1 zero_lt_one zero_lt_one
    (fun x => Real.log x * Real.exp (-x))).mpr
  exact integrable_unit_density_of_integrableOn
    (integrableOn_log_exp_two.congr_fun
      (fun x hx => (unit_density_log_exp x hx).symm) measurableSet_Ioi)

/-- The exponentially weighted logarithmic moment contains Euler's constant and `log 2`. -/
theorem integral_log_mul_exp_expMeasure :
    (∫ x : ℝ, Real.log x * Real.exp (-x) ∂expMeasure 1) =
      -(Real.eulerMascheroniConstant + Real.log 2) / 2 := by
  change (∫ x : ℝ, Real.log x * Real.exp (-x) ∂GammaLaw.law 1 1) = _
  rw [GammaLaw.integral_density 1 1 zero_lt_one zero_lt_one,
    integral_unit_density _ (integrableOn_log_exp_two.congr_fun
      (fun x hx => (unit_density_log_exp x hx).symm) measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioi unit_density_log_exp, integral_log_exp_two]

/-- The upper logarithmic exponential moment, with `Ei(-t)` on the negative branch. -/
theorem upper_log_expMeasure (t : ℝ) (ht : 0 < t) :
    (∫ x in Ici t, Real.log x ∂expMeasure 1) =
      Real.exp (-t) * Real.log t - expIntegral (-t) := by
  change (∫ x in Ici t, Real.log x ∂GammaLaw.law 1 1) = _
  rw [GammaLaw.setIntegral_density 1 1 zero_lt_one zero_lt_one _ measurableSet_Ici,
    setIntegral_congr_set (Ioi_ae_eq_Ici (μ := volume)).symm]
  have he : (∫ x in Ioi t, GammaLaw.density 1 1 x * Real.log x) =
      ∫ x in Ioi t, Real.log x * Real.exp (-x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    exact unit_density_log x (ht.trans hx)
  rw [he, upper_log_exp t ht]

end

end GeoLean.Statistics.GumbelExponentialIntegral
