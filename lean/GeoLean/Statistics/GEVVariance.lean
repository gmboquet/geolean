import GeoLean.Statistics.GeneralizedExtremeValueLaw
import Mathlib.Probability.Moments.Variance

/-!
# Variance of the nonzero-shape GEV law

The squared exponential-coordinate moment is finite for shape below
one half. Centering uses the first coordinate moment, so the location
cancels and the variance is a scaled difference of Gamma moments.
-/

namespace GeoLean.Statistics.GEVVariance

open MeasureTheory ProbabilityTheory Set
open GeneralizedExtremeValueLaw (coordinate law)
open scoped ProbabilityTheory

theorem variance_nonzero (μ σ ξ : ℝ) (hξ : ξ ≠ 0) (hξ₂ : ξ < 1 / 2) :
    Var[(fun x : ℝ => x); law μ σ ξ] =
      (σ / ξ) ^ 2 * (Real.Gamma (1 - 2 * ξ) - Real.Gamma (1 - ξ) ^ 2) := by
  let a := σ / ξ
  let g := Real.Gamma (1 - ξ)
  let f := fun t : ℝ => t ^ (-ξ)
  let f₂ := fun t : ℝ => t ^ (-(2 * ξ))
  have hξ₁ : ξ < 1 := by linarith
  have h₁ : 0 < 1 - ξ := by linarith
  have h₂ : 0 < 1 - 2 * ξ := by linarith
  have hiv : Integrable f (expMeasure 1) := by
    simpa [f, show 1 - ξ - 1 = -ξ by ring] using
      GeneralizedExtremeValueLaw.integrable_rpow_exp (1 - ξ) h₁
  have hiv₂ : Integrable f₂ (expMeasure 1) := by
    simpa [f₂, show 1 - 2 * ξ - 1 = -(2 * ξ) by ring] using
      GeneralizedExtremeValueLaw.integrable_rpow_exp (1 - 2 * ξ) h₂
  have hv : (∫ t, f t ∂expMeasure 1) = g := by
    simpa [f, g, show 1 - ξ - 1 = -ξ by ring] using
      GeneralizedExtremeValueLaw.integral_rpow_exp (1 - ξ) h₁
  have hv₂ : (∫ t, f₂ t ∂expMeasure 1) = Real.Gamma (1 - 2 * ξ) := by
    simpa [f₂, show 1 - 2 * ξ - 1 = -(2 * ξ) by ring] using
      GeneralizedExtremeValueLaw.integral_rpow_exp (1 - 2 * ξ) h₂
  have hmeas : Measurable (fun x : ℝ => (x - (μ - a + a * g)) ^ 2) := by fun_prop
  letI := isProbabilityMeasure_expMeasure (r := 1) zero_lt_one
  change Var[id; law μ σ ξ] = _
  rw [variance_eq_integral (measurable_id.aemeasurable : AEMeasurable (id : ℝ → ℝ) (law μ σ ξ))]
  simp only [id_eq]
  rw [GeneralizedExtremeValueLaw.first_moment_nonzero μ σ ξ hξ hξ₁, law,
    integral_map (GeneralizedExtremeValueLaw.coordinate_measurable μ σ ξ).aemeasurable hmeas.aestronglyMeasurable]
  change (∫ t, (coordinate μ σ ξ t - (μ - a + a * g)) ^ 2 ∂expMeasure 1) = _
  have he : (fun t => (coordinate μ σ ξ t - (μ - a + a * g)) ^ 2) =ᵐ[expMeasure 1]
      fun t => a ^ 2 * (f₂ t - (2 * g) * f t + g ^ 2) := by
    filter_upwards [GeneralizedExtremeValueLaw.exp_pos_ae] with t ht
    have hp : Real.exp (-ξ * Real.log t) = f t := by
      simp [f, Real.rpow_def_of_pos ht, mul_comm]
    have hs : (f t) ^ 2 = f₂ t := by
      change (t ^ (-ξ)) ^ (2 : ℕ) = t ^ (-(2 * ξ))
      rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
      congr 1
      ring
    unfold coordinate
    rw [if_neg hξ, hp, ← hs]
    change (μ + a * (f t - 1) - (μ - a + a * g)) ^ 2 = _
    ring
  have hmul : Integrable (fun t => (2 * g) * f t) (expMeasure 1) := hiv.const_mul _
  have hadd := integral_add (hiv₂.sub hmul) (integrable_const (g ^ 2))
  have hsub := integral_sub hiv₂ hmul
  simp only [Pi.sub_apply] at hadd
  rw [integral_congr_ae he, integral_const_mul, hadd, hsub, integral_const_mul, hv, hv₂,
    integral_const, measureReal_univ_eq_one, one_smul]
  change a ^ 2 * (Real.Gamma (1 - 2 * ξ) - 2 * g * g + g ^ 2) =
    a ^ 2 * (Real.Gamma (1 - 2 * ξ) - g ^ 2)
  ring

end GeoLean.Statistics.GEVVariance
