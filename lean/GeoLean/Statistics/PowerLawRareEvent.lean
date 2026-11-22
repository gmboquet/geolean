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

theorem event_weight (endpoint x : ℝ) :
    (eventDensity endpoint).weight x = (Ioc 0 endpoint).indicator powerDensity x := by
  by_cases inside : x ∈ Ioc 0 endpoint
  · simp [EventDensity.weight, eventDensity, density, inside, ENNReal.toReal_ofReal (powerDensity_nonnegative inside.1.le)]
  · simp [EventDensity.weight, eventDensity, inside]

theorem powerDensity_squared {x : ℝ} (nonnegative : 0 ≤ x) :
    (powerDensity x) ^ 2 = (9 / 16 : ℝ) * x ^ (-1 / 2 : ℝ) := by
  have power : (x ^ (-1 / 4 : ℝ)) ^ 2 = x ^ (-1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast (x ^ (-1 / 4 : ℝ)) 2, ← Real.rpow_mul nonnegative]
    norm_num
  rw [powerDensity, mul_pow, power]
  norm_num

theorem event_weight_squared (endpoint x : ℝ) :
    ((eventDensity endpoint).weight x) ^ 2 =
      (Ioc 0 endpoint).indicator (fun point => (9 / 16 : ℝ) * point ^ (-1 / 2 : ℝ)) x := by
  rw [event_weight]
  by_cases inside : x ∈ Ioc 0 endpoint
  · simp [inside, powerDensity_squared inside.1.le]
  · simp [inside]

theorem proposal_restrict_event {endpoint : ℝ} (within : endpoint ≤ 1) :
    proposal.restrict (Ioc 0 endpoint) = (volume : Measure ℝ).restrict (Ioc 0 endpoint) :=
  Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right within)

theorem event_probability {endpoint : ℝ} (nonnegative : 0 ≤ endpoint) (within : endpoint ≤ 1) :
    target.real (Ioc 0 endpoint) = endpoint ^ (3 / 4 : ℝ) := by
  rw [← (eventDensity endpoint).expected_weight]
  simp_rw [event_weight]
  rw [integral_indicator measurableSet_Ioc, proposal_restrict_event within, powerDensity_integral nonnegative]

theorem event_square_integrable {endpoint : ℝ} (within : endpoint ≤ 1) :
    MemLp (eventDensity endpoint).weight 2 proposal := by
  apply (memLp_two_iff_integrable_sq (eventDensity endpoint).weight_measurable.aestronglyMeasurable).mpr
  change Integrable (fun x => ((eventDensity endpoint).weight x) ^ 2) proposal
  simp_rw [event_weight_squared]
  rw [integrable_indicator_iff measurableSet_Ioc, IntegrableOn, proposal_restrict_event within]
  exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := endpoint)
    (r := (-1 / 2 : ℝ)) (by norm_num)).1.const_mul _

theorem event_second_moment {endpoint : ℝ} (nonnegative : 0 ≤ endpoint) (within : endpoint ≤ 1) :
    (∫ x, ((eventDensity endpoint).weight x) ^ 2 ∂proposal) = (9 / 8 : ℝ) * endpoint ^ (1 / 2 : ℝ) := by
  simp_rw [event_weight_squared]
  rw [integral_indicator measurableSet_Ioc, proposal_restrict_event within,
    ← intervalIntegral.integral_of_le nonnegative, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  rw [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero]
  ring

private theorem sixteenth_pow (exponent : ℝ) :
    (1 / 16 : ℝ) ^ exponent = (1 / 2 : ℝ) ^ ((4 : ℝ) * exponent) := by
  calc
    _ = ((1 / 2 : ℝ) ^ (4 : ℕ)) ^ exponent := by
      rw [show (1 / 2 : ℝ) ^ (4 : ℕ) = 1 / 16 by norm_num]
    _ = _ := by
      simpa only [Nat.cast_ofNat] using
        (Real.rpow_natCast_mul (x := (1 / 2 : ℝ)) (by norm_num) 4 exponent).symm

theorem rare_event_probability : target.real (Ioc (0 : ℝ) (1 / 16)) = 1 / 8 := by
  rw [event_probability (by norm_num) (by norm_num), sixteenth_pow,
    show (4 : ℝ) * (3 / 4) = (↑(3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem rare_event_second_moment :
    (∫ x, ((eventDensity (1 / 16)).weight x) ^ 2 ∂proposal) = (9 / 32 : ℝ) := by
  rw [event_second_moment (by norm_num) (by norm_num), sixteenth_pow,
    show (4 : ℝ) * (1 / 2) = (↑(2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  norm_num

theorem rare_event_essentially_unbounded (cap : ℝ) :
    ¬ ∀ᵐ x ∂proposal, (eventDensity (1 / 16)).weight x ≤ cap := by
  let scale : ℝ := 2 + (4 / 3) * max cap 0
  let endpoint := (scale⁻¹) ^ (4 : ℕ)
  have scaleLower : 2 ≤ scale := by
    unfold scale
    linarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4 / 3) (le_max_right cap 0)]
  have scalePositive : 0 < scale := lt_of_lt_of_le (by norm_num) scaleLower
  have inverseSmall : scale⁻¹ ≤ (1 / 2 : ℝ) := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) scaleLower
  have endpointPositive : 0 < endpoint := pow_pos (inv_pos.mpr scalePositive) _
  have endpointSmall : endpoint ≤ (1 / 16 : ℝ) := by
    calc
      endpoint ≤ (1 / 2 : ℝ) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (inv_nonneg.mpr scalePositive.le) inverseSmall 4
      _ = _ := by norm_num
  have endpointPower : endpoint ^ (-1 / 4 : ℝ) = scale := by
    calc
      _ = (scale⁻¹) ^ ((↑(4 : ℕ) : ℝ) * (-1 / 4 : ℝ)) :=
        (Real.rpow_natCast_mul (inv_nonneg.mpr scalePositive.le) 4 _).symm
      _ = _ := by
        rw [show (↑(4 : ℕ) : ℝ) * (-1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]
  have exceeds : cap < (3 / 4 : ℝ) * scale := by
    unfold scale
    linarith [le_max_left cap (0 : ℝ)]
  have positiveMass : 0 < proposal (Ioc 0 endpoint) := by
    have insideUnit : Ioc 0 endpoint ⊆ Ioc (0 : ℝ) 1 :=
      Ioc_subset_Ioc_right (endpointSmall.trans (by norm_num))
    rw [proposal, Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr insideUnit,
      Real.volume_Ioc, sub_zero]
    exact ENNReal.ofReal_pos.mpr endpointPositive
  have exceedsOn : Ioc 0 endpoint ⊆ {x | ¬ (eventDensity (1 / 16)).weight x ≤ cap} := by
    intro point inside
    have insideEvent : point ∈ Ioc (0 : ℝ) (1 / 16) :=
      ⟨inside.1, inside.2.trans endpointSmall⟩
    have monotonePower := Real.rpow_le_rpow_of_nonpos inside.1 inside.2 (by norm_num : (-1 / 4 : ℝ) ≤ 0)
    rw [endpointPower] at monotonePower
    simp only [Set.mem_setOf_eq, event_weight, Set.indicator_of_mem insideEvent, powerDensity, not_le]
    exact exceeds.trans_le (mul_le_mul_of_nonneg_left monotonePower (by norm_num))
  intro bounded
  have null := ae_iff.mp bounded
  have massBound := measure_mono (μ := proposal) exceedsOn
  rw [null] at massBound
  exact (not_lt_of_ge massBound) positiveMass

#print axioms powerDensity_measurable
#print axioms powerDensity_integrable
#print axioms powerDensity_integral
#print axioms proposal_normalized
#print axioms target_normalized
#print axioms eventDensity
#print axioms event_weight
#print axioms event_weight_squared
#print axioms event_square_integrable
#print axioms rare_event_probability
#print axioms rare_event_second_moment
#print axioms rare_event_essentially_unbounded

end GeoLean.Statistics.PowerLawRareEvent
