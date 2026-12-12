import GeoLean.Statistics.LogLogisticAnalyticBridges
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The incomplete-beta/hypergeometric bridge for the log-logistic law

This module proves the remaining positive truncated-moment identity by
comparing derivatives on the open unit interval.  The hypergeometric derivative
is obtained from its existing formal power series; no Euler-integral or
series/integral interchange theorem is assumed.
-/

namespace GeoLean.Statistics.LogLogisticHypergeometricBridge

open MeasureTheory Set
open ProbabilityTheory (beta)
open ContinuousRankedProbabilityScore (cdf)
open LogLogisticLaw (law)
open LogLogisticCRPS (lowerMomentReference)

noncomputable section

private noncomputable def hcoeff (r : ℝ) (n : ℕ) : ℝ :=
  (Nat.factorial n : ℝ) / (ascPochhammer ℝ n).eval (1 + r)

private noncomputable def hgeom (r z : ℝ) : ℝ := ₂F₁ (1 : ℝ) 1 (1 + r) z

private theorem pochhammer_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (1 + r) :=
  ascPochhammer_pos n (1 + r) (by linarith)

private theorem hcoeff_pos {r : ℝ} (hr : 0 < r) (n : ℕ) : 0 < hcoeff r n := by
  exact div_pos (by exact_mod_cast n.factorial_pos) (pochhammer_pos hr n)

private theorem hcoeff_zero (r : ℝ) : hcoeff r 0 = 1 := by
  simp [hcoeff]

private theorem hcoeff_succ {r : ℝ} (hr : 0 < r) (n : ℕ) :
    hcoeff r (n + 1) = hcoeff r n * ((n + 1 : ℕ) / (1 + r + n)) := by
  rw [hcoeff, hcoeff, ascPochhammer_succ_eval, Nat.factorial_succ]
  push_cast
  have h₁ := (pochhammer_pos hr n).ne'
  have h₂ : 1 + r + (n : ℝ) ≠ 0 := by positivity
  field_simp

private theorem series_radius {r : ℝ} (hr : 0 < r) :
    (ordinaryHypergeometricSeries ℝ (1 : ℝ) 1 (1 + r)).radius = 1 := by
  apply ordinaryHypergeometricSeries_radius_eq_one
  intro n
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith

private theorem mem_unit_ball {z : ℝ} (hz : ‖z‖ < 1) :
    z ∈ EMetric.ball (0 : ℝ) 1 := by
  rw [EMetric.mem_ball, edist_zero_eq_enorm, ← ofReal_norm_eq_enorm]
  exact ENNReal.ofReal_lt_one.mpr hz

private theorem ordinary_coeff_eq_hcoeff (r : ℝ) (n : ℕ) :
    ((Nat.factorial n : ℝ)⁻¹ * (ascPochhammer ℝ n).eval (1 : ℝ) *
      (ascPochhammer ℝ n).eval (1 : ℝ) * ((ascPochhammer ℝ n).eval (1 + r))⁻¹) =
      hcoeff r n := by
  rw [ascPochhammer_eval_one, hcoeff]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

private theorem hasSum_hcoeff {r z : ℝ} (hr : 0 < r) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => hcoeff r n * z ^ n) (hgeom r z) := by
  let p := ordinaryHypergeometricSeries ℝ (1 : ℝ) 1 (1 + r)
  have hp := p.hasFPowerSeriesOnBall (by rw [series_radius hr]; exact zero_lt_one)
  have hz' : z ∈ EMetric.ball (0 : ℝ) p.radius := by
    rw [series_radius hr]
    exact mem_unit_ball hz
  have hs := hp.hasSum hz'
  dsimp [p] at hs
  simpa only [hgeom, ordinaryHypergeometric, ordinaryHypergeometricSeries_apply_eq,
    ordinary_coeff_eq_hcoeff, smul_eq_mul, zero_add] using hs

private theorem summable_hcoeff {r z : ℝ} (hr : 0 < r) (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ => hcoeff r n * z ^ n) :=
  (hasSum_hcoeff hr hz).summable

private theorem hasSum_hcoeff_deriv {r z : ℝ} (hr : 0 < r) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (n + 1 : ℝ) * hcoeff r (n + 1) * z ^ n)
      (deriv (hgeom r) z) := by
  let p := ordinaryHypergeometricSeries ℝ (1 : ℝ) 1 (1 + r)
  have hp := p.hasFPowerSeriesOnBall (by rw [series_radius hr]; exact zero_lt_one)
  have hz' : z ∈ EMetric.ball (0 : ℝ) p.radius := by
    rw [series_radius hr]
    exact mem_unit_ball hz
  have hs := hp.fderiv.hasSum hz'
  have hs' := (ContinuousLinearMap.apply ℝ ℝ 1).hasSum hs
  dsimp [p] at hs'
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    ContinuousLinearMap.smul_apply, FormalMultilinearSeries.derivSeries_coeff_one,
    FormalMultilinearSeries.coeff_ofScalars, ordinaryHypergeometricSeries,
    ordinaryHypergeometricCoefficient, ordinary_coeff_eq_hcoeff, nsmul_eq_mul, smul_eq_mul,
    fderiv_deriv, zero_add] at hs'
  convert hs' using 1
  ext n
  push_cast
  ring

private theorem hcoeff_recurrence {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (1 + r + n) * hcoeff r (n + 1) = (n + 1 : ℝ) * hcoeff r n := by
  rw [hcoeff_succ hr n]
  have hp : 1 + r + (n : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

private theorem hcoeff_ode_recurrence {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (n + 2 : ℝ) * hcoeff r (n + 2) - (n + 1 : ℝ) * hcoeff r (n + 1) +
      r * hcoeff r (n + 2) - hcoeff r (n + 1) = 0 := by
  have h := hcoeff_recurrence hr (n + 1)
  push_cast at h ⊢
  nlinarith [h]

private theorem hcoeff_ode_base {r : ℝ} (hr : 0 < r) :
    hcoeff r 1 + r * hcoeff r 1 = 1 := by
  have h := hcoeff_succ hr 0
  rw [hcoeff_zero, zero_add] at h
  have hp : 1 + r ≠ 0 := by positivity
  norm_num at h ⊢
  rw [h]
  field_simp

private theorem hgeom_ode {r z : ℝ} (hr : 0 < r) (hz0 : 0 < z) (hz1 : z < 1) :
    z * (1 - z) * deriv (hgeom r) z + (r - z) * (hgeom r z - 1) = z := by
  have hz : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hz0]
  have hH := hasSum_hcoeff hr hz
  have hD := hasSum_hcoeff_deriv hr hz
  have hA : HasSum (fun n : ℕ => hcoeff r (n + 1) * z ^ (n + 1)) (hgeom r z - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 hH
    simpa [hcoeff_zero] using h
  have hAt : HasSum (fun n : ℕ => hcoeff r (n + 2) * z ^ (n + 2))
      (hgeom r z - 1 - hcoeff r 1 * z) := by
    have h := (hasSum_nat_add_iff' 1).2 hA
    simpa [pow_succ] using h
  have hDz : HasSum (fun n : ℕ => (n + 1 : ℝ) * hcoeff r (n + 1) * z ^ (n + 1))
      (z * deriv (hgeom r) z) := by
    convert hD.mul_left z using 1 <;> simp [pow_succ, mul_assoc, mul_comm]
  have hDzt : HasSum (fun n : ℕ => (n + 2 : ℝ) * hcoeff r (n + 2) * z ^ (n + 2))
      (z * deriv (hgeom r) z - hcoeff r 1 * z) := by
    have h := (hasSum_nat_add_iff' 1).2 hDz
    convert h using 1
    · ext n
      push_cast
      ring
    · simp
  have hDzz : HasSum (fun n : ℕ => (n + 1 : ℝ) * hcoeff r (n + 1) * z ^ (n + 2))
      (z ^ 2 * deriv (hgeom r) z) := by
    convert hD.mul_left (z ^ 2) using 1 <;> simp [pow_succ, mul_assoc, mul_comm]
  have hArt : HasSum (fun n : ℕ => r * hcoeff r (n + 2) * z ^ (n + 2))
      (r * (hgeom r z - 1 - hcoeff r 1 * z)) := by
    convert hAt.mul_left r using 1 <;> simp [mul_assoc]
  have hAz : HasSum (fun n : ℕ => hcoeff r (n + 1) * z ^ (n + 2))
      (z * (hgeom r z - 1)) := by
    convert hA.mul_left z using 1 <;> simp [pow_succ, mul_assoc, mul_comm]
  have hzero : HasSum (fun _ : ℕ => (0 : ℝ))
      ((z * deriv (hgeom r) z - hcoeff r 1 * z) - z ^ 2 * deriv (hgeom r) z +
        r * (hgeom r z - 1 - hcoeff r 1 * z) - z * (hgeom r z - 1)) := by
    have h := ((hDzt.sub hDzz).add hArt).sub hAz
    convert h using 1
    ext n
    have hn := hcoeff_ode_recurrence hr n
    push_cast at hn ⊢
    linear_combination -(z ^ 2 * z ^ n) * hn
  have hzero' := hasSum_zero.unique hzero
  have hbase := hcoeff_ode_base hr
  ring_nf at hzero' hbase ⊢
  nlinarith

private noncomputable def boundary (r z : ℝ) : ℝ :=
  z ^ r * (1 - z) ^ (1 - r) * (hgeom r z - 1)

private theorem hgeom_differentiableAt {r z : ℝ} (hr : 0 < r) (hz : ‖z‖ < 1) :
    DifferentiableAt ℝ (hgeom r) z := by
  let p := ordinaryHypergeometricSeries ℝ (1 : ℝ) 1 (1 + r)
  have hp := p.hasFPowerSeriesOnBall (by rw [series_radius hr]; exact zero_lt_one)
  have hz' : z ∈ EMetric.ball (0 : ℝ) p.radius := by
    rw [series_radius hr]
    exact mem_unit_ball hz
  exact (hp.differentiableOn z hz').differentiableAt (EMetric.isOpen_ball.mem_nhds hz')

private theorem hgeom_continuousAt {r z : ℝ} (hr : 0 < r) (hz : ‖z‖ < 1) :
    ContinuousAt (hgeom r) z :=
  (hgeom_differentiableAt hr hz).continuousAt

private theorem boundary_hasDerivAt {r z : ℝ} (hr : 0 < r) (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt (boundary r) (z ^ r * (1 - z) ^ (-r)) z := by
  have hz : ‖z‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hz0]
  have hz' : 0 < 1 - z := sub_pos.mpr hz1
  have h₁ := Real.hasDerivAt_rpow_const (x := z) (p := r) (Or.inl hz0.ne')
  have h₂base := (hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id z)
  have h₂ := h₂base.rpow_const (p := 1 - r) (Or.inl hz'.ne')
  have h₂' : HasDerivAt (fun t : ℝ => (1 - t) ^ (1 - r))
      (-((1 - r) * (1 - z) ^ (1 - r - 1))) z := by
    convert h₂ using 1 <;> simp [Pi.sub_apply, id_eq] <;> ring
  have hH := (hgeom_differentiableAt hr hz).hasDerivAt
  have h := (h₁.mul h₂').mul (hH.sub_const 1)
  have hode := hgeom_ode hr hz0 hz1
  have hpow : (1 - z) ^ (1 - r) = (1 - z) * (1 - z) ^ (-r) := by
    rw [show 1 - r = 1 + (-r) by ring, Real.rpow_add hz', Real.rpow_one]
  rw [Real.rpow_sub_one hz0.ne'] at h
  convert h using 1
  simp only [Pi.mul_apply]
  rw [show 1 - r - 1 = -r by ring, hpow]
  field_simp [hz0.ne']
  ring_nf at hode ⊢
  nlinarith

private theorem boundary_continuousOn {r z : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz1 : z < 1) : ContinuousOn (boundary r) (Icc 0 z) := by
  apply ContinuousOn.mul
  · apply ContinuousOn.mul
    · exact (continuous_id.rpow_const (fun _ => Or.inr hr.le)).continuousOn
    · exact ((continuous_const.sub continuous_id).rpow_const (p := 1 - r)
        (fun _ => Or.inr (by linarith))).continuousOn
  · apply ContinuousOn.sub
    · intro x hx
      apply (hgeom_continuousAt hr ?_).continuousWithinAt
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x < 1 := hx.2.trans_lt hz1
      rw [Real.norm_eq_abs, abs_of_nonneg hx0]
      exact hx1
    · exact continuousOn_const

private theorem beta_kernel_intervalIntegrable {r z : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    IntervalIntegrable (fun u : ℝ => u ^ r * (1 - u) ^ (-r)) volume 0 z := by
  apply IntervalIntegrable.mul_continuousOn
  · exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  · exact (continuousOn_const.sub continuousOn_id).rpow_const (fun x hx => by
      have hx' : x ∈ Icc (0 : ℝ) z := by simpa [uIcc_of_le hz0] using hx
      exact Or.inl (sub_pos.mpr (hx'.2.trans_lt hz1)).ne')

private theorem integral_beta_kernel {r z : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    (∫ u in 0..z, u ^ r * (1 - u) ^ (-r)) = boundary r z := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz0
    (boundary_continuousOn hr hr1 hz1)
    (fun x hx => boundary_hasDerivAt hr hx.1 (hx.2.trans hz1))
    (beta_kernel_intervalIntegrable hr hr1 hz0 hz1)
  rw [h]
  simp [boundary, Real.zero_rpow hr.ne']

private theorem beta_mul_cdf {r z : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    beta (1 + r) (1 - r) * cdf (BetaLaw.law (1 + r) (1 - r)) z =
      ∫ u in 0..z, u ^ r * (1 - u) ^ (-r) := by
  have hp : 0 < 1 + r := by linarith
  have hq : 0 < 1 - r := by linarith
  have hcdf := BetaLaw.setIntegral_density (1 + r) (1 - r) hp hq
    (fun _ => 1) (measurableSet_Iic (a := z))
  rw [setIntegral_const, smul_eq_mul, mul_one] at hcdf
  simp only [mul_one] at hcdf
  change beta (1 + r) (1 - r) * (BetaLaw.law (1 + r) (1 - r)).real (Iic z) = _
  rw [hcdf, ← integral_const_mul, intervalIntegral.integral_of_le hz0,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx0 : 0 < x
  · by_cases hxz : x ≤ z
    · have hx1 : x < 1 := hxz.trans_lt hz1
      simp only [Set.indicator_of_mem, mem_Iic, mem_Ioc, hx0, hxz, and_self]
      rw [BetaLaw.density, ProbabilityTheory.betaPDFReal, if_pos ⟨hx0, hx1⟩]
      rw [show 1 + r - 1 = r by ring, show 1 - r - 1 = -r by ring]
      field_simp [(ProbabilityTheory.beta_pos hp hq).ne']
    · simp [Set.indicator, hx0, hxz]
  · simp [Set.indicator, BetaLaw.density, ProbabilityTheory.betaPDFReal, hx0]

private theorem beta_cdf_boundary {r z : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz0 : 0 ≤ z) (hz1 : z < 1) :
    beta (1 + r) (1 - r) * cdf (BetaLaw.law (1 + r) (1 - r)) z =
      z ^ r * (1 - z) ^ (1 - r) * (₂F₁ (1 : ℝ) 1 (1 + r) z - 1) := by
  rw [beta_mul_cdf hr hr1 hz0 hz1, integral_beta_kernel hr hr1 hz0 hz1]
  rfl

/-- The normalized incomplete beta CDF is the printed hypergeometric boundary
term.  This is the identity left after `lower_first_moment_eq_beta_cdf`. -/
theorem beta_cdf_hypergeometric_identity (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hy : 0 < y) :
    a * beta (1 + 1 / b) (1 - 1 / b) *
        cdf (BetaLaw.law (1 + 1 / b) (1 - 1 / b)) (y ^ b / (a ^ b + y ^ b)) =
      y * (1 - y ^ b / (a ^ b + y ^ b)) *
        (₂F₁ (1 : ℝ) 1 (1 + 1 / b) (y ^ b / (a ^ b + y ^ b)) - 1) := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have hr : 0 < 1 / b := one_div_pos.mpr hb0
  have hr1 : 1 / b < 1 := (div_lt_one hb0).mpr hb
  have hden : 0 < a ^ b + y ^ b :=
    add_pos (Real.rpow_pos_of_pos ha b) (Real.rpow_pos_of_pos hy b)
  let z := y ^ b / (a ^ b + y ^ b)
  have hz0 : 0 < z := div_pos (Real.rpow_pos_of_pos hy b) hden
  have hz1 : z < 1 := by
    rw [div_lt_one hden]
    exact lt_add_of_pos_left _ (Real.rpow_pos_of_pos ha b)
  have hzmem : z ∈ Ioo (0 : ℝ) 1 := ⟨hz0, hz1⟩
  change a * beta (1 + 1 / b) (1 - 1 / b) *
      cdf (BetaLaw.law (1 + 1 / b) (1 - 1 / b)) z =
    y * (1 - z) * (₂F₁ (1 : ℝ) 1 (1 + 1 / b) z - 1)
  have hbc := beta_cdf_boundary hr hr1 hz0.le hz1
  have hqy : LogLogisticAnalyticBridges.quantile a b z = y := by
    apply le_antisymm
    · exact (LogLogisticAnalyticBridges.quantile_le_iff ha hb0 hzmem hy).mpr le_rfl
    · by_contra h
      have hlt : LogLogisticAnalyticBridges.quantile a b z < y := lt_of_not_ge h
      exact (lt_irrefl z)
        ((LogLogisticAnalyticBridges.quantile_lt_iff ha hb0 hzmem hy).mp hlt)
  have hscale : a * z ^ (1 / b) * (1 - z) ^ (-(1 / b)) = y := by
    unfold LogLogisticAnalyticBridges.quantile at hqy
    rw [Real.div_rpow hz0.le (sub_nonneg.mpr hz1.le)] at hqy
    simpa [div_eq_mul_inv, Real.rpow_neg (sub_nonneg.mpr hz1.le), mul_assoc] using hqy
  have hpow : (1 - z) ^ (1 - 1 / b) = (1 - z) * (1 - z) ^ (-(1 / b)) := by
    rw [show 1 - 1 / b = 1 + (-(1 / b)) by ring,
      Real.rpow_add (sub_pos.mpr hz1), Real.rpow_one]
  calc
    a * beta (1 + 1 / b) (1 - 1 / b) *
        cdf (BetaLaw.law (1 + 1 / b) (1 - 1 / b)) z =
        a * (beta (1 + 1 / b) (1 - 1 / b) *
          cdf (BetaLaw.law (1 + 1 / b) (1 - 1 / b)) z) := by ring
    _ = a * (z ^ (1 / b) * (1 - z) ^ (1 - 1 / b) *
        (₂F₁ (1 : ℝ) 1 (1 + 1 / b) z - 1)) := by rw [hbc]
    _ = (a * z ^ (1 / b) * (1 - z) ^ (-(1 / b))) * (1 - z) *
        (₂F₁ (1 : ℝ) 1 (1 + 1 / b) z - 1) := by rw [hpow]; ring
    _ = y * (1 - z) * (₂F₁ (1 : ℝ) 1 (1 + 1 / b) z - 1) := by rw [hscale]

/-- The positive truncated first moment, with no analytic bridge hypothesis. -/
theorem lower_first_moment_of_pos (a b y : ℝ) (ha : 0 < a) (hb : 1 < b)
    (hy : 0 < y) :
    (∫ x in Iic y, x ∂law a b) = lowerMomentReference a b y := by
  rw [LogLogisticAnalyticBridges.lower_first_moment_eq_beta_cdf a b y ha hb hy,
    beta_cdf_hypergeometric_identity a b y ha hb hy]
  have hden : a ^ b + y ^ b ≠ 0 :=
    (add_pos (Real.rpow_pos_of_pos ha b) (Real.rpow_pos_of_pos hy b)).ne'
  have hcomp : 1 - y ^ b / (a ^ b + y ^ b) = a ^ b / (a ^ b + y ^ b) := by
    field_simp
    ring
  rw [hcomp]
  rfl

#print axioms beta_cdf_hypergeometric_identity
#print axioms lower_first_moment_of_pos

end

end GeoLean.Statistics.LogLogisticHypergeometricBridge
