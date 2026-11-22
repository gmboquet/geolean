import GeoLean.Statistics.ImportanceMoment
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A continuous power-law target with unbounded rare-event importance weights. -/
namespace GeoLean.Statistics.PowerLawRareEvent

open MeasureTheory Set
open scoped ENNReal
open ImportanceMoment

noncomputable def proposal : Measure ℝ := (volume : Measure ℝ).restrict (Ioc 0 1)

instance : IsProbabilityMeasure proposal where
  measure_univ := by simp [proposal, Real.volume_Ioc]

theorem proposal_normalized : proposal univ = 1 := measure_univ

noncomputable def powerDensity (x : ℝ) : ℝ := (3 / 4 : ℝ) * x ^ (-1 / 4 : ℝ)

theorem powerDensity_nonnegative {x : ℝ} (nonnegative : 0 ≤ x) : 0 ≤ powerDensity x :=
  mul_nonneg (by norm_num) (Real.rpow_nonneg nonnegative _)

theorem powerDensity_measurable : Measurable powerDensity := by
  have away : ContinuousOn powerDensity ({0}ᶜ : Set ℝ) := by
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const (fun x hx => Or.inl (mem_compl_singleton_iff.mp hx))
  exact measurable_of_measurable_on_compl_singleton 0 (continuousOn_iff_continuous_restrict.mp away).measurable

theorem powerDensity_integrable (endpoint : ℝ) :
    IntegrableOn powerDensity (Ioc 0 endpoint) := by
  exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := endpoint)
    (r := (-1 / 4 : ℝ)) (by norm_num)).1.const_mul _

theorem powerDensity_integral {endpoint : ℝ} (nonnegative : 0 ≤ endpoint) :
    (∫ x in Ioc 0 endpoint, powerDensity x) = endpoint ^ (3 / 4 : ℝ) := by
  rw [← intervalIntegral.integral_of_le nonnegative]
  change (∫ x in (0 : ℝ)..endpoint, (3 / 4 : ℝ) * x ^ (-1 / 4 : ℝ)) = _
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 4))]
  rw [show (-1 / 4 : ℝ) + 1 = 3 / 4 by norm_num, Real.zero_rpow (by norm_num : (3 / 4 : ℝ) ≠ 0), sub_zero]
  ring

noncomputable def density (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (powerDensity x)

theorem density_measurable : Measurable density := powerDensity_measurable.ennreal_ofReal

noncomputable def target : Measure ℝ := proposal.withDensity density

instance : IsProbabilityMeasure target where
  measure_univ := by
    have integrable : Integrable powerDensity proposal := powerDensity_integrable 1
    have nonnegative : 0 ≤ᵐ[proposal] powerDensity := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
        (measurableSet_Ioc : MeasurableSet (Ioc (0 : ℝ) 1))] with x hx
      exact powerDensity_nonnegative hx.1.le
    rw [target, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    unfold density
    rw [← ofReal_integral_eq_lintegral_ofReal integrable nonnegative]
    change ENNReal.ofReal (∫ x in Ioc 0 (1 : ℝ), powerDensity x) = 1
    rw [powerDensity_integral (by norm_num : (0 : ℝ) ≤ 1), Real.one_rpow, ENNReal.ofReal_one]

theorem target_normalized : target univ = 1 := measure_univ

/-- Retain only the part of the target density on the selected event. -/
noncomputable def eventDensity (endpoint : ℝ) : EventDensity target proposal (Ioc 0 endpoint) where
  event_measurable := measurableSet_Ioc
  density := (Ioc 0 endpoint).indicator density
  density_measurable := density_measurable.indicator measurableSet_Ioc
  density_finite := Filter.Eventually.of_forall fun x => by
    by_cases inside : x ∈ Ioc 0 endpoint <;> simp [inside, density]
  exact_restriction := by
    rw [target, restrict_withDensity measurableSet_Ioc, withDensity_indicator measurableSet_Ioc]

#print axioms powerDensity_measurable
#print axioms powerDensity_integrable
#print axioms powerDensity_integral
#print axioms proposal_normalized
#print axioms target_normalized
#print axioms eventDensity

end GeoLean.Statistics.PowerLawRareEvent
