import GeoLean.Statistics.GaussianConditionalRegression

/-!
# The population regression interpretation of Gupta et al. (2009)

Printed p. 83, Eqs. (12)–(14). Gaussian parameters are oriented with the
simulated value as predictor and observed value as response. The regression
line of observations on simulations has unit slope at variability ratio
equal to positive correlation. Its intercept also has to vanish for the
conditional mean to agree with the simulated value.
-/

namespace GeoLean.Hydrology.Gupta2009GaussianRegression

open MeasureTheory ProbabilityTheory
open GeoLean.Statistics.GaussianConditionalRegression

theorem observation_given_simulation (p : Parameters) :
    ∀ᵐ simulation ∂p.jointMeasure.fst,
      (∫ observation, observation ∂condDistrib Prod.snd Prod.fst p.jointMeasure simulation) =
        p.correlation / (p.observationStd / p.responseStd) * simulation + p.intercept := by
  have hslope : p.slope = p.correlation / (p.observationStd / p.responseStd) := by
    rw [Parameters.slope, div_div_eq_mul_div]
  filter_upwards [p.conditional_integral_eq_affine] with s hs
  rwa [hslope] at hs

theorem unit_slope_of_variability_eq_correlation (p : Parameters)
    (hopt : p.observationStd / p.responseStd = p.correlation) :
    p.slope = 1 := by
  unfold Parameters.slope
  rw [← hopt]
  field_simp [p.responseStd_pos.ne', p.observationStd_pos.ne']

/-- The exact one-to-one conditional mean additionally requires matched means. -/
theorem unit_slope_one_to_one_iff (p : Parameters) (hslope : p.slope = 1) :
    (∀ᵐ simulation ∂p.jointMeasure.fst,
      (∫ observation, observation ∂condDistrib Prod.snd Prod.fst p.jointMeasure simulation) =
        simulation) ↔ p.responseMean = p.observationMean := by
  have hmean : ∀ᵐ simulation ∂p.jointMeasure.fst,
      (∫ observation, observation ∂condDistrib Prod.snd Prod.fst p.jointMeasure simulation) =
        simulation + (p.responseMean - p.observationMean) := by
    simpa [Parameters.intercept, hslope] using p.conditional_integral_eq_affine
  constructor
  · intro h
    have heq : ∀ᵐ simulation ∂p.jointMeasure.fst,
        simulation + (p.responseMean - p.observationMean) = simulation := by
      filter_upwards [hmean, h] with s ha hb using ha.symm.trans hb
    haveI : IsProbabilityMeasure p.jointMeasure.fst := by rw [p.jointMeasure_fst]; infer_instance
    obtain ⟨s, hs⟩ := heq.exists
    linarith
  · intro h
    simpa [h] using hmean

end GeoLean.Hydrology.Gupta2009GaussianRegression
