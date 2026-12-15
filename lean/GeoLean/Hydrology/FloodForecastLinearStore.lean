import GeoLean.Continuum.OrientedMeshConservation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
Continuous storage and flow under a constant affine boundary on one time
segment. The mathematical model assumes constant net rain and positive
residence time. It does not supply field evidence for the closure.
-/

namespace GeoLean.Hydrology.FloodForecastLinearStore

open Set MeasureTheory
open scoped BigOperators

noncomputable def retained (residence elapsed : ℝ) : ℝ :=
  Real.exp (-(elapsed / residence))

noncomputable def storage (initial netRain residence elapsed : ℝ) : ℝ :=
  netRain * residence + retained residence elapsed * (initial - netRain * residence)

noncomputable def outletDepth (initial netRain residence elapsed : ℝ) : ℝ :=
  initial + netRain * elapsed - storage initial netRain residence elapsed

theorem retention_range {residence elapsed : ℝ} (positive : 0 < residence)
    (nonnegative : 0 ≤ elapsed) :
    0 < retained residence elapsed ∧ retained residence elapsed ≤ 1 :=
  ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg nonnegative positive.le))⟩

theorem initial_value (initial netRain residence : ℝ) :
    storage initial netRain residence 0 = initial := by
  simp [storage, retained]

theorem storage_derivative (initial netRain residence elapsed : ℝ) (hnz : residence ≠ 0) :
    HasDerivAt (storage initial netRain residence)
      (netRain - storage initial netRain residence elapsed / residence) elapsed := by
  have htime : HasDerivAt (fun t : ℝ => -(t / residence)) (-(1 / residence)) elapsed := by
    simpa only [id_eq] using ((hasDerivAt_id elapsed).div_const residence).neg
  have h := (htime.exp.mul_const (initial - netRain * residence)).const_add (netRain * residence)
  convert h using 1
  unfold storage retained
  field_simp
  <;> ring

theorem nonnegative_storage {initial netRain residence elapsed : ℝ}
    (hinitial : 0 ≤ initial) (hrain : 0 ≤ netRain) (hresidence : 0 < residence)
    (helapsed : 0 ≤ elapsed) :
    0 ≤ storage initial netRain residence elapsed := by
  have hweight := retention_range hresidence helapsed
  have hform : storage initial netRain residence elapsed =
      retained residence elapsed * initial +
        (1 - retained residence elapsed) * (netRain * residence) := by
    unfold storage
    ring
  rw [hform]
  exact add_nonneg (mul_nonneg hweight.1.le hinitial)
    (mul_nonneg (sub_nonneg.mpr hweight.2) (mul_nonneg hrain hresidence.le))

theorem initial_contraction (initial other netRain residence elapsed : ℝ) :
    |storage initial netRain residence elapsed - storage other netRain residence elapsed| =
      retained residence elapsed * |initial - other| := by
  have hpos : 0 ≤ retained residence elapsed := (Real.exp_pos _).le
  rw [show storage initial netRain residence elapsed -
      storage other netRain residence elapsed = retained residence elapsed * (initial - other) by
        unfold storage
        ring, abs_mul, abs_of_nonneg hpos]

theorem unique_on_open_interval (domain : Set ℝ) (state : ℝ → ℝ)
    (initial netRain residence : ℝ) (hnz : residence ≠ 0)
    (hopen : IsOpen domain) (hconnected : IsPreconnected domain)
    (hzero : 0 ∈ domain) (hinit : state 0 = initial)
    (hode : ∀ t ∈ domain, HasDerivAt state (netRain - state t / residence) t)
    {elapsed : ℝ} (ht : elapsed ∈ domain) :
    state elapsed = storage initial netRain residence elapsed := by
  let factor : ℝ → ℝ := fun t => Real.exp (t / residence) * (state t - netRain * residence)
  have hfactor : ∀ t ∈ domain, HasDerivAt factor 0 t := by
    intro t hmem
    have htime : HasDerivAt (fun s : ℝ => s / residence) (1 / residence) t := by
      simpa only [id_eq] using (hasDerivAt_id t).div_const residence
    have h := htime.exp.mul ((hode t hmem).sub_const (netRain * residence))
    convert h using 1
    field_simp
    <;> ring
  have hconstant : factor elapsed = factor 0 :=
    hopen.is_const_of_deriv_eq_zero hconnected
      (fun t hmem => (hfactor t hmem).differentiableAt.differentiableWithinAt)
      (fun t hmem => (hfactor t hmem).deriv) ht hzero
  change Real.exp (elapsed / residence) * (state elapsed - netRain * residence) =
    Real.exp (0 / residence) * (state 0 - netRain * residence) at hconstant
  simp only [zero_div, Real.exp_zero, one_mul, hinit] at hconstant
  unfold storage retained
  rw [Real.exp_neg]
  calc
    state elapsed = netRain * residence +
        (Real.exp (elapsed / residence))⁻¹ *
          (Real.exp (elapsed / residence) * (state elapsed - netRain * residence)) := by
      field_simp [ne_of_gt (Real.exp_pos (elapsed / residence))]
      <;> ring
    _ = _ := by rw [hconstant]

theorem discharge_integral (initial netRain residence elapsed : ℝ) (hnz : residence ≠ 0) :
    (∫ t in 0..elapsed, storage initial netRain residence t / residence) =
      outletDepth initial netRain residence elapsed := by
  have hcont : Continuous (fun t => storage initial netRain residence t / residence) := by
    unfold storage retained
    fun_prop
  have hint : ∀ t ∈ uIcc (0 : ℝ) elapsed,
      HasDerivAt (outletDepth initial netRain residence)
        (storage initial netRain residence t / residence) t := by
    intro t _
    have h := (((hasDerivAt_id t).const_mul netRain).const_add initial).sub
      (storage_derivative initial netRain residence t hnz)
    convert h using 1 <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hint hcont.intervalIntegrable]
  simp [outletDepth, initial_value]

theorem outlet_nonnegative {initial netRain residence elapsed : ℝ}
    (hi : 0 ≤ initial) (hr : 0 ≤ netRain) (hτ : 0 < residence) (ht : 0 ≤ elapsed) :
    0 ≤ outletDepth initial netRain residence elapsed := by
  rw [← discharge_integral initial netRain residence elapsed hτ.ne']
  exact intervalIntegral.integral_nonneg ht
    (fun t hm => div_nonneg (nonnegative_storage hi hr hτ hm.1) hτ.le)

theorem water_balance (initial rain fraction residence elapsed : ℝ) :
    storage initial (fraction * rain) residence elapsed +
      outletDepth initial (fraction * rain) residence elapsed +
      (1 - fraction) * rain * elapsed = initial + rain * elapsed := by
  unfold outletDepth
  ring

theorem mean_discharge_mm (area depth span : ℚ) :
    (depth / 1000) * area / span = area * depth / (1000 * span) := by
  rw [div_mul_eq_mul_div, div_div]
  ring

theorem mean_discharge_mm_per_hour (area rate : ℚ) :
    (rate / 1000) * area / 3600 = area * rate / 3600000 := by ring

noncomputable def negativeExpTaylor (degree : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (degree + 1), (-1 : ℝ)^k * x^k / (k.factorial : ℝ)

private theorem taylor_representation (degree : ℕ) {x : ℝ} (hx : 0 < x) :
    taylorWithinEval (fun s : ℝ => Real.exp ((-1 : ℝ) * s)) degree (Icc 0 x) 0 x =
      negativeExpTaylor degree x := by
  rw [taylor_within_apply, negativeExpTaylor]
  apply Finset.sum_congr rfl
  intro k _
  have hdiff : ContDiff ℝ k (fun s : ℝ => Real.exp ((-1 : ℝ) * s)) := by fun_prop
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hx) hdiff.contDiffAt
    (left_mem_Icc.mpr hx.le), iteratedDeriv_exp_const_mul]
  simp [smul_eq_mul, div_eq_mul_inv]
  <;> ring

theorem alternating_pair {x : ℝ} (hx : 0 ≤ x) :
    negativeExpTaylor 7 x ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ negativeExpTaylor 8 x := by
  rcases eq_or_lt_of_le hx with hzero | hpos
  · subst x
    simp [negativeExpTaylor, Finset.sum_range_succ]
  · have h7 : ContDiff ℝ (7 + 1) (fun s : ℝ => Real.exp ((-1 : ℝ) * s)) := by fun_prop
    have h8 : ContDiff ℝ (8 + 1) (fun s : ℝ => Real.exp ((-1 : ℝ) * s)) := by fun_prop
    have remainder7 := taylor_mean_remainder_lagrange_iteratedDeriv (n := 7) hpos h7.contDiffOn
    have remainder8 := taylor_mean_remainder_lagrange_iteratedDeriv (n := 8) hpos h8.contDiffOn
    obtain ⟨a, _, ha⟩ := remainder7
    obtain ⟨b, _, hb⟩ := remainder8
    rw [taylor_representation 7 hpos, iteratedDeriv_exp_const_mul] at ha
    rw [taylor_representation 8 hpos, iteratedDeriv_exp_const_mul] at hb
    norm_num at ha hb
    have hpos7 : 0 ≤ Real.exp (-a) * x^8 / 40320 := by positivity
    have hpos8 : 0 ≤ Real.exp (-b) * x^9 / 362880 := by positivity
    constructor <;> linarith

theorem square_after_range_reduction (x low high : ℝ)
    (hlo : 0 ≤ low) (hbound : low ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ high) :
    low ^ 2 ≤ Real.exp (-(2 * x)) ∧ Real.exp (-(2 * x)) ≤ high ^ 2 := by
  have hpower : Real.exp (-(2 * x)) = Real.exp (-x) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    <;> ring
  rw [hpower]
  exact ⟨pow_le_pow_left₀ hlo hbound.1 2,
    pow_le_pow_left₀ (Real.exp_pos _).le hbound.2 2⟩

#print axioms storage_derivative
#print axioms unique_on_open_interval
#print axioms discharge_integral
#print axioms alternating_pair
#print axioms square_after_range_reduction

end GeoLean.Hydrology.FloodForecastLinearStore
