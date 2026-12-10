import GeoLean.Numerics.GeometricSeriesRemainder
import GeoLean.Statistics.GaussianShiftedAbsoluteMoments

/-!
# Truncation of the shifted Gaussian absolute-moment series

The Gamma recurrence and the even factorial give a one-step recurrence
for the nonnegative summands. A bound on that ratio gives an explicit
error interval for the finite sum in exact real arithmetic.
-/

namespace GeoLean.Statistics.GaussianShiftedMomentTruncation

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

noncomputable section

def summand (p m : ℝ) (v : ℝ≥0) (k : ℕ) : ℝ :=
  Real.exp (-GaussianShiftedAbsoluteMoments.shiftExponent m v) *
    (GaussianShiftedAbsoluteMoments.coefficient m v k *
      GaussianAbsoluteMoments.moment (p + 2 * (k : ℝ)) v)

def partialMoment (p m : ℝ) (v : ℝ≥0) (n : ℕ) : ℝ :=
  if v = 0 then |m| ^ p else ∑ k ∈ Finset.range n, summand p m v k

def ratio (p m : ℝ) (v : ℝ≥0) (k : ℕ) : ℝ :=
  GaussianShiftedAbsoluteMoments.shiftExponent m v *
    ((k : ℝ) + (p + 1) / 2) / (((k : ℝ) + 1) * ((k : ℝ) + 1 / 2))

private theorem order_step (p : ℝ) (hp : 0 < p) {v : ℝ≥0} (hv : v ≠ 0) :
    GaussianAbsoluteMoments.moment (p + 2) v =
      ((v : ℝ) * (p + 1)) * GaussianAbsoluteMoments.moment p v := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  unfold GaussianAbsoluteMoments.moment
  rw [show (p + 2) / 2 = p / 2 + 1 by ring,
    show (p + 2 + 1) / 2 = (p + 1) / 2 + 1 by ring,
    Real.rpow_add (by positivity), Real.rpow_one, Real.Gamma_add_one (by positivity)]
  ring

private theorem coefficient_step (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    GaussianShiftedAbsoluteMoments.coefficient m v (k + 1) =
      (m / (v : ℝ)) ^ 2 * GaussianShiftedAbsoluteMoments.coefficient m v k /
        ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1)) := by
  unfold GaussianShiftedAbsoluteMoments.coefficient
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  push_cast
  rw [pow_succ, pow_succ, show 2 * (k : ℝ) + 1 + 1 = 2 * (k : ℝ) + 2 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem summand_step (p : ℝ) (hp : 0 < p) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (k : ℕ) :
    summand p m v (k + 1) = ratio p m v k * summand p m v k := by
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  unfold summand ratio GaussianShiftedAbsoluteMoments.shiftExponent
  rw [coefficient_step, show p + 2 * ((k + 1 : ℕ) : ℝ) = p + 2 * (k : ℝ) + 2 by push_cast; ring,
    order_step _ (by positivity) hv]
  have hk₁ : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk₂ : (0 : ℝ) < (k : ℝ) + 1 / 2 := by positivity
  have hk₃ : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hk₄ : (0 : ℝ) < 2 * (k : ℝ) + 2 := by positivity
  field_simp [hv', hk₁.ne', hk₂.ne', hk₃.ne', hk₄.ne']
  ring

theorem summand_nonneg (p : ℝ) (hp : 0 < p) (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    0 ≤ summand p m v k := by
  have h : 0 < p + 2 * (k : ℝ) := by positivity
  rw [summand, ← GaussianAbsoluteMoments.absolute_power_integral _ h]
  exact mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (GaussianShiftedAbsoluteMoments.coefficient_nonneg m v k)
      (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _))

theorem summand_summable (p : ℝ) (hp : 0 < p) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Summable (summand p m v) :=
  (GaussianShiftedAbsoluteMoments.hasSum_moment_series p hp m hv).summable.mul_left _

theorem moment_eq_tsum (p : ℝ) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    GaussianShiftedAbsoluteMoments.moment p m v = ∑' k, summand p m v k := by
  rw [GaussianShiftedAbsoluteMoments.moment, if_neg hv]
  simp only [summand, tsum_mul_left]

theorem remainder_of_ratio_bound (p : ℝ) (hp : 0 < p) (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0)
    (n : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hbound : ∀ k, n ≤ k → ratio p m v k ≤ q) :
    0 ≤ GaussianShiftedAbsoluteMoments.moment p m v - partialMoment p m v n ∧
      GaussianShiftedAbsoluteMoments.moment p m v - partialMoment p m v n ≤
        summand p m v n / (1 - q) := by
  rw [moment_eq_tsum p m hv, partialMoment, if_neg hv]
  refine Numerics.GeometricSeriesRemainder.partial_sum_remainder _ (summand_summable p hp m hv)
    (summand_nonneg p hp m v) n hq hq' ?_
  intro k hk
  rw [summand_step p hp m hv k]
  exact mul_le_mul_of_nonneg_right (hbound k hk) (summand_nonneg p hp m v k)

theorem ratio_le_half (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4) (m : ℝ) (v : ℝ≥0)
    (hlambda : GaussianShiftedAbsoluteMoments.shiftExponent m v ≤ 1 / 2)
    (k : ℕ) (hk : 2 ≤ k) : ratio p m v k ≤ 1 / 2 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hnum : 0 ≤ (k : ℝ) + (p + 1) / 2 := by positivity
  have hprod : (k : ℝ) + (p + 1) / 2 ≤ ((k : ℝ) + 1) * ((k : ℝ) + 1 / 2) := by
    nlinarith [sq_nonneg ((k : ℝ) - 2)]
  unfold ratio
  apply (div_le_iff₀ (by positivity)).2
  exact (mul_le_mul_of_nonneg_right hlambda hnum).trans
    (mul_le_mul_of_nonneg_left hprod (by norm_num))

theorem small_shift_remainder (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4) (m : ℝ) {v : ℝ≥0}
    (hlambda : GaussianShiftedAbsoluteMoments.shiftExponent m v ≤ 1 / 2)
    (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ GaussianShiftedAbsoluteMoments.moment p m v - partialMoment p m v n ∧
      GaussianShiftedAbsoluteMoments.moment p m v - partialMoment p m v n ≤ 2 * summand p m v n := by
  by_cases hv : v = 0
  · simp only [GaussianShiftedAbsoluteMoments.moment, partialMoment, if_pos hv, sub_self, le_refl,
      true_and]
    exact mul_nonneg (by norm_num) (summand_nonneg p hp m v n)
  · have h := remainder_of_ratio_bound p hp m hv n (q := 1 / 2) (by norm_num) (by norm_num)
      (fun k hk => ratio_le_half p hp hp₄ m v hlambda k (hn.trans hk))
    exact ⟨h.1, h.2.trans_eq (by ring)⟩


theorem centered_partial_exact (p : ℝ) (hp : 0 < p) (v : ℝ≥0) (n : ℕ) (hn : 0 < n) :
    GaussianShiftedAbsoluteMoments.moment p 0 v = partialMoment p 0 v n := by
  by_cases hv : v = 0
  · simp [GaussianShiftedAbsoluteMoments.moment, partialMoment, hv]
  have hzero (k : ℕ) (hk : k ≠ 0) : summand p 0 v k = 0 := by
    have hpow : (2 * k : ℕ) ≠ 0 := by omega
    simp [summand, GaussianShiftedAbsoluteMoments.coefficient, zero_pow hpow]
  have htail : (∑' k, summand p 0 v (k + 1)) = 0 := by
    simp [hzero]
  rw [moment_eq_tsum p 0 hv, partialMoment, if_neg hv,
    (summand_summable p hp 0 hv).tsum_eq_zero_add, htail, add_zero]
  rw [Finset.sum_eq_single 0]
  · intro k _ hk
    exact hzero k hk
  · intro h
    exact (h (Finset.mem_range.mpr hn)).elim

private theorem centered_moment_le_thirteen (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4) (v : ℝ≥0)
    (hvmax : (v : ℝ) ≤ 2) : GaussianAbsoluteMoments.moment p v ≤ 13 := by
  have hpow (x : ℝ) : |x| ^ p ≤ 1 + |x| ^ (4 : ℝ) := by
    by_cases hx : |x| ≤ 1
    · exact (Real.rpow_le_one (abs_nonneg _) hx hp.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _))
    · exact (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hp₄).trans
        (le_add_of_nonneg_left zero_le_one)
  have h₄ := GaussianAbsoluteMoments.integrable_absolute_power 4 (by norm_num) 0 v
  rw [← GaussianAbsoluteMoments.absolute_power_integral p hp]
  calc
    _ ≤ ∫ x : ℝ, 1 + |x| ^ (4 : ℝ) ∂gaussianReal 0 v :=
      integral_mono (GaussianAbsoluteMoments.integrable_absolute_power p hp.le 0 v)
        ((integrable_const 1).add h₄) hpow
    _ = 1 + 3 * (v : ℝ)^2 := by
      rw [integral_add (integrable_const _) h₄,
        GaussianAbsoluteMoments.absolute_power_integral 4 (by norm_num),
        GaussianAbsoluteMoments.moment_four, integral_const, measureReal_univ_eq_one, one_smul]
    _ ≤ 13 := by
      have hv₂ := pow_le_pow_left₀ (show 0 ≤ (v : ℝ) by positivity) hvmax 2
      linarith

private theorem summand_zero_le_thirteen (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4) (m : ℝ)
    (v : ℝ≥0) (hvmax : (v : ℝ) ≤ 2) : summand p m v 0 ≤ 13 := by
  have hexp : Real.exp (-GaussianShiftedAbsoluteMoments.shiftExponent m v) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    unfold GaussianShiftedAbsoluteMoments.shiftExponent
    exact neg_nonpos.mpr (by positivity)
  simp only [summand, GaussianShiftedAbsoluteMoments.coefficient, mul_zero,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, Nat.cast_zero, add_zero]
  exact (mul_le_mul_of_nonneg_right hexp
    (by rw [← GaussianAbsoluteMoments.absolute_power_integral p hp]
        exact integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)).trans
    (by simpa using centered_moment_le_thirteen p hp hp₄ v hvmax)

private theorem ratio_zero_le_five_halves (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4) (m : ℝ)
    (v : ℝ≥0) (hlambda : GaussianShiftedAbsoluteMoments.shiftExponent m v ≤ 1 / 2) :
    ratio p m v 0 ≤ 5 / 2 := by
  have h := mul_le_mul_of_nonneg_right hlambda (show 0 ≤ p + 1 by positivity)
  unfold ratio
  push_cast
  norm_num
  linarith

private theorem ratio_one_le_one (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4) (m : ℝ)
    (v : ℝ≥0) (hlambda : GaussianShiftedAbsoluteMoments.shiftExponent m v ≤ 1 / 2) :
    ratio p m v 1 ≤ 1 := by
  have h := mul_le_mul_of_nonneg_right hlambda (show 0 ≤ 1 + (p + 1) / 2 by positivity)
  unfold ratio
  push_cast
  norm_num
  linarith

theorem small_shift_absolute_remainder (p : ℝ) (hp : 0 < p) (hp₄ : p ≤ 4) (m : ℝ)
    {v : ℝ≥0} (hvmax : (v : ℝ) ≤ 2)
    (hlambda : GaussianShiftedAbsoluteMoments.shiftExponent m v ≤ 1 / 2)
    (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ GaussianShiftedAbsoluteMoments.moment p m v - partialMoment p m v n ∧
      GaussianShiftedAbsoluteMoments.moment p m v - partialMoment p m v n ≤
        65 * (1 / 2 : ℝ) ^ (n - 2) := by
  by_cases hv : v = 0
  · simp only [GaussianShiftedAbsoluteMoments.moment, partialMoment, if_pos hv, sub_self,
      le_refl, true_and]
    positivity
  have htwo : summand p m v 2 ≤ 65 / 2 := by
    calc
      summand p m v 2 = ratio p m v 1 * summand p m v 1 := summand_step p hp m hv 1
      _ ≤ 1 * summand p m v 1 := mul_le_mul_of_nonneg_right (ratio_one_le_one p hp hp₄ m v hlambda)
        (summand_nonneg p hp m v 1)
      _ = ratio p m v 0 * summand p m v 0 := by rw [one_mul, summand_step p hp m hv 0]
      _ ≤ (5 / 2) * summand p m v 0 :=
        mul_le_mul_of_nonneg_right (ratio_zero_le_five_halves p hp hp₄ m v hlambda)
          (summand_nonneg p hp m v 0)
      _ ≤ 65 / 2 := by
        have h := mul_le_mul_of_nonneg_left (summand_zero_le_thirteen p hp hp₄ m v hvmax)
          (by norm_num : (0 : ℝ) ≤ 5 / 2)
        linarith
  have hstep (k : ℕ) (hk : 2 ≤ k) : summand p m v (k + 1) ≤ (1 / 2 : ℝ) * summand p m v k := by
    rw [summand_step p hp m hv k]
    exact mul_le_mul_of_nonneg_right (ratio_le_half p hp hp₄ m v hlambda k hk)
      (summand_nonneg p hp m v k)
  have hterm := Numerics.GeometricSeriesRemainder.term_bound (summand p m v) 2
    (by norm_num : (0 : ℝ) ≤ 1 / 2) hstep (n - 2)
  rw [Nat.sub_add_cancel hn] at hterm
  obtain ⟨hnonneg, hbound⟩ := small_shift_remainder p hp hp₄ m hlambda n hn
  refine ⟨hnonneg, hbound.trans ?_⟩
  calc
    _ ≤ 2 * (summand p m v 2 * (1 / 2 : ℝ) ^ (n - 2)) := by linarith
    _ ≤ 2 * ((65 / 2) * (1 / 2 : ℝ) ^ (n - 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right htwo (by positivity)) (by norm_num)
    _ = _ := by ring

end

end GeoLean.Statistics.GaussianShiftedMomentTruncation
