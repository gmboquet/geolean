import GeoLean.Statistics.HydrographScore
import GeoLean.Statistics.AffineCalibrationSkill
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Hydrograph efficiency comparisons in Krause, Boyle and Bäse (2005)

DOI 10.5194/adgeo-5-89-2005, Section 2 and the proportional and
progressive replacement experiments of Section 3. The score equations
reuse paired moments and the common loss definitions.
-/

namespace GeoLean.Hydrology.Krause2005Efficiency

open GeoLean.Statistics
open ForecastEfficiency HydrographScore
open AffineForecastScores (affine covariance_affine variance_affine mse_affine)
open PairedLeastSquares (gradient)
open scoped BigOperators

variable {Index : Type*} [Fintype Index] [Nonempty Index]

noncomputable def slopeWeightedSquare (r b : ℝ) : ℝ :=
  if b ≤ 1 then |b| * r ^ 2 else |b|⁻¹ * r ^ 2

theorem weighted_correlation_range (r b : ℝ) (hb : 0 ≤ b) :
    0 ≤ slopeWeightedSquare r b ∧ slopeWeightedSquare r b ≤ r ^ 2 := by
  unfold slopeWeightedSquare
  rw [abs_of_nonneg hb]
  split_ifs with h
  · exact ⟨mul_nonneg hb (sq_nonneg _), mul_le_of_le_one_left (sq_nonneg _) h⟩
  · have hp : 0 < b := by linarith [lt_of_not_ge h]
    have hle : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_of_not_ge h)
    exact ⟨mul_nonneg (inv_nonneg.2 hp.le) (sq_nonneg _),
      mul_le_of_le_one_left (sq_nonneg _) hle⟩

omit [Nonempty Index] in
theorem correlation_square_in_unit_interval (sim obs : Index → ℝ)
    (hs : 0 < variance sim) (ho : 0 < variance obs) :
    0 ≤ pearson sim obs ^ 2 ∧ pearson sim obs ^ 2 ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (EfficiencyOptimization.pearson_abs_le_one sim obs hs ho) 2

theorem equation_3 (sim obs : Index → ℝ) : efficiency 2 sim obs = nse sim obs :=
  efficiency_two_eq_nse _ _

omit [Nonempty Index] in
theorem equations_4_to_6 (sim obs : Index → ℝ) (power : ℕ)
    (hp : power ≠ 0) (hpotential : 0 < potentialError power sim obs) :
    (0 ≤ agreement power sim obs ∧ agreement power sim obs ≤ 1) ∧
      (agreement power sim obs = 1 ↔ sim = obs) :=
  ⟨agreement_between_zero_and_one _ _ _ hpotential,
    agreement_eq_one_iff _ _ _ hp hpotential⟩

omit [Nonempty Index] in
theorem equations_7_and_8 (sim obs : Index → ℝ) :
    let rel := ∑ i, ((obs i - sim i) / obs i) ^ 2
    relativeEfficiency sim obs =
      1 - rel / (∑ i, ((obs i - mean obs) / mean obs) ^ 2) ∧
    relativeAgreement sim obs =
      1 - rel / (∑ i, ((|sim i - mean obs| + |obs i - mean obs|) / mean obs) ^ 2) := by
  dsimp only
  simp only [relativeEfficiency, relativeAgreement, relativeError, baselineError, absoluteError,
    potentialError, div_pow, ← Finset.sum_div, sq_abs, and_self]

/-- A proportional forecast in a nonconstant record has squared Pearson
correlation one, even though its forward slope is the multiplicative gain. -/
theorem proportional_forecast_scores (obs : Index → ℝ) (gain : ℝ)
    (hg : 0 < gain) (hv : 0 < variance obs) :
    let sim := affine gain 0 obs
    pearson sim obs = 1 ∧ gradient obs sim = gain ∧
      nse sim obs = 1 - ((gain - 1) ^ 2 * variance obs +
          ((gain - 1) * mean obs) ^ 2) / variance obs := by
  let sim := affine gain 0 obs
  have hvar : 0 < variance sim := by
    rw [show sim = affine gain 0 obs from rfl, variance_affine]
    exact mul_pos (sq_pos_of_pos hg) hv
  have hsd : standardDeviation sim = gain * standardDeviation obs := by
    unfold standardDeviation
    rw [show sim = affine gain 0 obs from rfl, variance_affine,
      Real.sqrt_mul (sq_nonneg gain), Real.sqrt_sq hg.le]
  have hsd' : 0 < standardDeviation obs := Real.sqrt_pos.2 hv
  have hsq : standardDeviation obs ^ 2 = variance obs := Real.sq_sqrt hv.le
  have hc : pearson sim obs = 1 := by
    rw [pearson, hsd, show sim = affine gain 0 obs from rfl, covariance_affine, ← hsq]
    field_simp [hg.ne', hsd'.ne']
  have hratio : standardDeviation sim / standardDeviation obs = gain := by
    rw [hsd, mul_div_cancel_right₀ _ hsd'.ne']
  have hgradient := (EfficiencyOptimization.regression_gradients sim obs hvar hv).2.1
  rw [hc, hratio, one_mul] at hgradient
  refine ⟨hc, hgradient, ?_⟩
  rw [nse, mse_affine, add_zero]

theorem example_one_slope_weight (obs : Index → ℝ) (hv : 0 < variance obs) :
    let sim := affine (7 / 10) 0 obs
    pearson sim obs ^ 2 = 1 ∧ slopeWeightedSquare (pearson sim obs) (gradient obs sim) = 7 / 10 := by
  obtain ⟨hr, hg, _⟩ := proportional_forecast_scores obs (7 / 10) (by norm_num) hv
  dsimp only
  rw [hr, hg, slopeWeightedSquare]
  norm_num

theorem proportional_forecast_log_efficiency (obs : Index → ℝ) (gain : ℝ)
    (hg : 0 < gain) (ho : ∀ i, 0 < obs i) :
    nse (fun i => Real.log (affine gain 0 obs i)) (fun i => Real.log (obs i)) =
      1 - (Real.log gain) ^ 2 / variance (fun i => Real.log (obs i)) := by
  have hlog : (fun i => Real.log (affine gain 0 obs i)) =
      affine 1 (Real.log gain) (fun i => Real.log (obs i)) := by
    funext i
    simp only [affine, add_zero, one_mul]
    rw [Real.log_mul hg.ne' (ho i).ne', add_comm]
  rw [hlog, nse, mse_affine]
  simp

/-- On a proportionally biased hydrograph, Erel exceeds E by exactly
the squared fractional bias. This relation is independent of the record
length and observational coefficient of variation. -/
theorem proportional_relative_efficiency_gap (obs : Index → ℝ) (gain : ℝ)
    (hpoint : ∀ i, obs i ≠ 0) (hv : 0 < variance obs) (hm : mean obs ≠ 0) :
    0 < baselineError 2 obs / mean obs ^ 2 ∧
      relativeEfficiency (affine gain 0 obs) obs =
        nse (affine gain 0 obs) obs + (gain - 1) ^ 2 := by
  have hcard : (Fintype.card Index : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hrel : relativeError (affine gain 0 obs) obs = Fintype.card Index * (gain - 1) ^ 2 := by
    have hterm (i : Index) : ((obs i - affine gain 0 obs i) / obs i) ^ 2 = (gain - 1) ^ 2 := by
      unfold affine
      field_simp [hpoint i]
      ring
    simp only [relativeError, hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hbase : baselineError 2 obs = variance obs * Fintype.card Index := by
    simp only [baselineError, absoluteError, sq_abs, variance, Fintype.expect_eq_sum_div_card,
      div_mul_cancel₀ _ hcard]
  constructor
  · rw [hbase]
    exact div_pos (mul_pos hv (by exact_mod_cast Fintype.card_pos)) (sq_pos_of_ne_zero hm)
  · rw [relativeEfficiency, hrel, hbase, nse, mse_affine, add_zero]
    field_simp [hcard, hv.ne']
    ring

/-- Using each observation as its residual's reference scale gives
a different score from scaling all residuals by the mean. -/
theorem relative_efficiency_differs_from_ordinary :
    let obs : Fin 2 → ℝ := ![1, 3]
    let sim : Fin 2 → ℝ := ![7 / 10, 21 / 10]
    relativeEfficiency sim obs = 16 / 25 ∧ efficiency 2 sim obs = 11 / 20 := by
  norm_num [relativeEfficiency, relativeError, efficiency, baselineError, absoluteError, mean,
    Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

/-- Section 2.5's ordering of the first- and second-power scores does
not hold for every positive record. Both denominators are positive. -/
theorem first_power_can_score_higher :
    let obs : Fin 2 → ℝ := ![1, 3]
    let sim : Fin 2 → ℝ := ![8, 3]
    efficiency 2 sim obs < efficiency 1 sim obs ∧ agreement 2 sim obs < agreement 1 sim obs := by
  norm_num [efficiency, agreement, baselineError, absoluteError, potentialError, mean,
    Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

/-- The relative agreement does not inherit the nonnegative lower bound
of the ordinary agreement, even when all discharges are positive. -/
theorem relative_agreement_negative_example :
    relativeAgreement (![5, 5] : Fin 2 → ℝ) (![1, 5] : Fin 2 → ℝ) = -(7 / 2 : ℝ) := by
  norm_num [relativeAgreement, relativeError, potentialError, mean,
    Fintype.expect_eq_sum_div_card, Fin.sum_univ_two]

theorem weighted_square_can_exceed_one_for_negative_slope :
    slopeWeightedSquare (-1) (-2) = 2 := by
  norm_num [slopeWeightedSquare]

theorem prefix_replacement_orders_efficiency {size : ℕ} (obs : Fin size → ℝ)
    (power count₁ count₂ : ℕ) (hcount : count₁ ≤ count₂) (hbase : 0 < baselineError power obs) :
    efficiency power (fun i => if i.val < count₁ then obs i else mean obs) obs ≤
      efficiency power (fun i => if i.val < count₂ then obs i else mean obs) obs := by
  let first k := Finset.univ.filter (fun i : Fin size => i.val < k)
  have hsubset : first count₁ ⊆ first count₂ := by
    intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hi).2.trans_le hcount⟩
  simpa [first] using replace_more_indices_improves_efficiency power obs _ _ hsubset hbase

end GeoLean.Hydrology.Krause2005Efficiency
