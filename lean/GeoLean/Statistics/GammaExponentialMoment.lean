import GeoLean.Statistics.GammaLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Exponential weighting of a gamma law

For a positive rate and shape, multiplying the density by `exp (q*x)`
changes its rate from `r` to `r-q`. The moment is finite exactly when
the new rate is positive. The same identity evaluates the omitted
moment above a finite truncation point.
-/

namespace GeoLean.Statistics.GammaExponentialMoment

open MeasureTheory Set ProbabilityTheory
open GammaLaw (law density)

noncomputable section

def factor (shape rate tilt : ℝ) : ℝ := (rate / (rate - tilt)) ^ shape

theorem density_exp_eq (shape rate tilt x : ℝ) (ha : 0 < shape) (hr : 0 < rate)
    (hq : tilt < rate) :
    density shape rate x * Real.exp (tilt * x) =
      factor shape rate tilt * density shape (rate - tilt) x := by
  have hd : 0 < rate - tilt := sub_pos.mpr hq
  by_cases hx : 0 ≤ x
  · simp only [density, gammaPDFReal, if_pos hx, factor, Real.div_rpow hr.le hd.le]
    calc
      _ = (rate ^ shape / Real.Gamma shape) * x ^ (shape - 1) *
          (Real.exp (-(rate * x)) * Real.exp (tilt * x)) := by ring
      _ = _ := by
        rw [← Real.exp_add, show -(rate * x) + tilt * x = -((rate - tilt) * x) by ring]
        field_simp [ne_of_gt (Real.rpow_pos_of_pos hd shape), ne_of_gt (Real.Gamma_pos_of_pos ha)]
  · simp [density, gammaPDFReal, hx]

theorem integrable_exp_iff (shape rate tilt : ℝ) (ha : 0 < shape) (hr : 0 < rate) :
    Integrable (fun x => Real.exp (tilt * x)) (law shape rate) ↔ tilt < rate := by
  rw [GammaLaw.integrable_iff_density shape rate ha hr]
  constructor
  · intro hi
    by_contra hn
    have hq : rate ≤ tilt := le_of_not_gt hn
    have hc : 0 < rate ^ shape / Real.Gamma shape := by positivity
    let c := rate ^ shape / Real.Gamma shape
    have htail : IntegrableOn (fun x => c⁻¹ * (density shape rate x * Real.exp (tilt * x)))
        (Ioi (1 : ℝ)) := hi.integrableOn.const_mul _
    have hp : IntegrableOn (fun x : ℝ => x ^ (shape - 1)) (Ioi (1 : ℝ)) := by
      apply htail.mono' (measurable_id'.pow_const _).aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
      have hx₀ : 0 ≤ x := by linarith [mem_Ioi.mp hx]
      have he : 1 ≤ Real.exp ((tilt - rate) * x) :=
        Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hq) hx₀)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx₀ _)]
      change x ^ (shape - 1) ≤ c⁻¹ * (density shape rate x * Real.exp (tilt * x))
      simp only [density, gammaPDFReal, if_pos hx₀]
      change x ^ (shape - 1) ≤ c⁻¹ * (c * x ^ (shape - 1) * Real.exp (-(rate * x)) * Real.exp (tilt * x))
      rw [show c⁻¹ * (c * x ^ (shape - 1) * Real.exp (-(rate * x)) * Real.exp (tilt * x)) =
        (c⁻¹ * c) * x ^ (shape - 1) * Real.exp ((tilt - rate) * x) by
          rw [show (tilt - rate) * x = -(rate * x) + tilt * x by ring, Real.exp_add]
          ring, inv_mul_cancel₀ hc.ne', one_mul]
      exact le_mul_of_one_le_right (Real.rpow_nonneg hx₀ _) he
    have hbad := (integrableOn_Ioi_rpow_iff (s := shape - 1) zero_lt_one).mp hp
    linarith
  · intro hq
    simp_rw [density_exp_eq shape rate tilt _ ha hr hq]
    exact (GammaLaw.density_integrable shape (rate - tilt) ha (sub_pos.mpr hq)).const_mul _

theorem integral_exp (shape rate tilt : ℝ) (ha : 0 < shape) (hr : 0 < rate) (hq : tilt < rate) :
    (∫ x, Real.exp (tilt * x) ∂law shape rate) = factor shape rate tilt := by
  rw [GammaLaw.integral_density shape rate ha hr]
  simp_rw [density_exp_eq shape rate tilt _ ha hr hq]
  rw [integral_const_mul, GammaLaw.integral_density_eq_one shape (rate - tilt) ha (sub_pos.mpr hq), mul_one]

theorem upper_integral_exp (shape rate tilt cutoff : ℝ) (ha : 0 < shape) (hr : 0 < rate)
    (hq : tilt < rate) :
    (∫ x in Ioi cutoff, Real.exp (tilt * x) ∂law shape rate) =
      factor shape rate tilt * (1 - cdf (law shape (rate - tilt)) cutoff) := by
  have hd : 0 < rate - tilt := sub_pos.mpr hq
  letI := GammaLaw.probability shape (rate - tilt) ha hd
  have ht := GammaLaw.setIntegral_density shape (rate - tilt) ha hd (fun _ => 1)
    (measurableSet_Ioi (a := cutoff))
  simp only [setIntegral_const, smul_eq_mul, mul_one] at ht
  rw [GammaLaw.setIntegral_density shape rate ha hr _ measurableSet_Ioi]
  simp_rw [density_exp_eq shape rate tilt _ ha hr hq]
  rw [integral_const_mul, ← ht, ← compl_Iic, measureReal_compl measurableSet_Iic,
    measureReal_univ_eq_one, cdf_eq_real]

end

end GeoLean.Statistics.GammaExponentialMoment
