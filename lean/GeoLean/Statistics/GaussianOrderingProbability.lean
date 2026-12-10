import GeoLean.Statistics.GaussianMixtureCRPS

/-!
# Probability of ordering two independent scalar draws

Taking the expectation of a CDF under another law gives the weak
ordering probability. For Gaussian laws this is the CDF at zero of
their independent difference, including the degenerate case.
-/

namespace GeoLean.Statistics.GaussianOrderingProbability

open MeasureTheory Set
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf)
open scoped NNReal

noncomputable section

theorem cdf_integral_eq_prod_ordering (F G : Measure ℝ)
    [IsProbabilityMeasure F] [IsProbabilityMeasure G] :
    (∫ x, cdf G x ∂F) = (F.prod G).real {p : ℝ × ℝ | p.2 ≤ p.1} := by
  let region : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  have hregion : MeasurableSet region := measurableSet_le measurable_snd measurable_fst
  let f : ℝ × ℝ → ℝ := region.indicator (fun _ => 1)
  have hf : Integrable f (F.prod G) := (integrable_const 1).indicator hregion
  have hslice (x : ℝ) : (fun y => f (x, y)) = (Iic x).indicator (fun _ => 1) := by
    funext y
    simp only [f, region, indicator, mem_setOf_eq, mem_Iic]
  calc
    _ = ∫ p, f p ∂F.prod G := by
      rw [integral_prod f hf]
      simp_rw [hslice, integral_indicator_const (1 : ℝ) measurableSet_Iic, smul_eq_mul, mul_one, cdf]
    _ = _ := by rw [show f = region.indicator (fun _ => 1) from rfl,
        integral_indicator_const (1 : ℝ) hregion, smul_eq_mul, mul_one]

theorem cdf_integral_eq_difference_cdf (m n : ℝ) (v u : ℝ≥0) :
    (∫ x, cdf (gaussianReal n u) x ∂gaussianReal m v) =
      cdf (gaussianReal (n - m) (u + v)) 0 := by
  let F := gaussianReal m v
  let G := gaussianReal n u
  change (∫ x, cdf G x ∂F) = _
  have hmap : (F.prod G).map (fun p => p.2 - p.1) = gaussianReal (n - m) (u + v) := by
    rw [show (fun p : ℝ × ℝ => p.2 - p.1) = (fun p : ℝ × ℝ => p.1 - p.2) ∘ Prod.swap from rfl,
      ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap]
    exact GaussianMixtureCRPS.gaussian_cross_difference_law n m u v
  rw [cdf_integral_eq_prod_ordering, cdf, ← hmap, Measure.real, Measure.real,
    Measure.map_apply (by fun_prop) measurableSet_Iic]
  have hpre : (fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' Iic 0 = {p | p.2 ≤ p.1} := by
    ext p
    simp
  rw [hpre]

end

end GeoLean.Statistics.GaussianOrderingProbability
