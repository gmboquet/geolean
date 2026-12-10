import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Integrals of a compact quadratic pulse

The pulse extends one unit to either side of its center. Its first
integral and lagged overlap supply the mean and covariance of a field
formed by summing pulses at Poisson-distributed uniform centers.
-/

namespace GeoLean.Statistics.QuadraticPulseOverlap

open MeasureTheory Set Function

noncomputable section

def pulse (x : ℝ) : ℝ := max 0 (1 - x ^ 2)

theorem continuous_pulse : Continuous pulse :=
  continuous_const.max (continuous_const.sub (continuous_id.pow 2))

theorem pulse_eq_poly {x : ℝ} (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    pulse x = 1 - x ^ 2 := by
  unfold pulse
  apply max_eq_right
  nlinarith [mul_nonneg (show 0 ≤ 1 - x by linarith) (show 0 ≤ 1 + x by linarith)]

theorem pulse_eq_zero {x : ℝ} (h : x ≤ -1 ∨ 1 ≤ x) : pulse x = 0 := by
  unfold pulse
  rcases h with h | h
  · exact max_eq_left (by nlinarith [sq_nonneg (x + 1)])
  · exact max_eq_left (by nlinarith [sq_nonneg (x - 1)])

theorem support_pulse : support pulse ⊆ Ioo (-1 : ℝ) 1 := by
  intro x hx
  refine ⟨lt_of_not_ge fun h => hx (pulse_eq_zero (Or.inl h)),
    lt_of_not_ge fun h => hx (pulse_eq_zero (Or.inr h))⟩

theorem integral_pulse : (∫ x : ℝ, pulse x) = 4 / 3 := by
  rw [← intervalIntegral.integral_eq_integral_of_support_subset
    (show support pulse ⊆ Ioc (-1 : ℝ) 1 from support_pulse.trans Ioo_subset_Ioc_self)]
  have he : (∫ x in (-1 : ℝ)..1, pulse x) = ∫ x in (-1 : ℝ)..1, (1 - x ^ 2) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact fun _ hx => pulse_eq_poly hx.1 hx.2
  rw [he, intervalIntegral.integral_sub (g := fun x : ℝ => x ^ 2) (continuous_const.intervalIntegrable _ _)
    ((continuous_id.pow 2).intervalIntegrable _ _), integral_one, integral_pow]
  norm_num

theorem overlap_near (lag : ℝ) (hlo : 0 ≤ lag) (hhi : lag ≤ 2) :
    (∫ x : ℝ, pulse x * pulse (x - lag)) =
      (16 / 15) * (1 + 3 * lag / 2 + lag ^ 2 / 4) * (1 - lag / 2) ^ 3 := by
  have hs : support (fun x => pulse x * pulse (x - lag)) ⊆ Ioc (lag - 1) 1 := by
    intro x hx
    have hmul := mem_support.1 hx
    have ha := support_pulse (a := x) (mem_support.2 ((mul_ne_zero_iff.mp hmul).1))
    have hb := support_pulse (a := x - lag) (mem_support.2 ((mul_ne_zero_iff.mp hmul).2))
    exact ⟨by linarith [hb.1], ha.2.le⟩
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  have he : (∫ x in lag - 1..1, pulse x * pulse (x - lag)) =
      ∫ x in lag - 1..1, (1 - x ^ 2) * (1 - (x - lag) ^ 2) := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le (by linarith : lag - 1 ≤ 1)]
    intro x hx
    have ha : -1 ≤ x := by linarith [hx.1]
    have hb : -1 ≤ x - lag := by linarith [hx.1]
    have hc : x - lag ≤ 1 := by linarith [hx.2]
    change pulse x * pulse (x - lag) = _
    rw [pulse_eq_poly ha hx.2, pulse_eq_poly hb hc]
  rw [he]
  let primitive := fun x : ℝ =>
    x ^ 5 / 5 - lag * x ^ 4 / 2 + (lag ^ 2 - 2) * x ^ 3 / 3 +
      lag * x ^ 2 + (1 - lag ^ 2) * x
  have hd (x : ℝ) : HasDerivAt primitive ((1 - x ^ 2) * (1 - (x - lag) ^ 2)) x := by
    have h := ((((hasDerivAt_pow 5 x).div_const 5).sub
      (((hasDerivAt_pow 4 x).const_mul lag).div_const 2)).add
      (((hasDerivAt_pow 3 x).const_mul (lag ^ 2 - 2)).div_const 3)).add
      ((hasDerivAt_pow 2 x).const_mul lag)
    have h' := h.add ((hasDerivAt_id x).const_mul (1 - lag ^ 2))
    convert h' using 1
    ring
  have hi : IntervalIntegrable (fun x => (1 - x ^ 2) * (1 - (x - lag) ^ 2)) volume
      (lag - 1) 1 := by apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) hi]
  dsimp [primitive]
  ring

theorem overlap_far (lag : ℝ) (h : 2 ≤ lag) : (∫ x : ℝ, pulse x * pulse (x - lag)) = 0 := by
  have hzero : (fun x => pulse x * pulse (x - lag)) = fun _ => (0 : ℝ) := by
    funext x
    by_cases hx : 1 ≤ x
    · simp [pulse_eq_zero (Or.inr hx)]
    · have hd : x - lag ≤ -1 := by linarith [lt_of_not_ge hx]
      simp [pulse_eq_zero (Or.inl hd)]
  rw [hzero, integral_zero]

theorem overlap_nonnegative_lag (lag : ℝ) (h : 0 ≤ lag) :
    (∫ x : ℝ, pulse x * pulse (x - lag)) =
      (16 / 15) * (1 + 3 * lag / 2 + lag ^ 2 / 4) * (max 0 (1 - lag / 2)) ^ 3 := by
  by_cases hl : lag ≤ 2
  · rw [overlap_near lag h hl, max_eq_right (by linarith : 0 ≤ 1 - lag / 2)]
  · rw [overlap_far lag (le_of_lt (lt_of_not_ge hl)),
      max_eq_left (by linarith [lt_of_not_ge hl] : 1 - lag / 2 ≤ 0)]
    norm_num

theorem integral_pulse_squared : (∫ x : ℝ, pulse x ^ 2) = 16 / 15 := by
  simpa [pow_two] using overlap_near 0 (by norm_num) (by norm_num)

end

end GeoLean.Statistics.QuadraticPulseOverlap
