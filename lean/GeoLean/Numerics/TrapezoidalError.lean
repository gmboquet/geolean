import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-!
# General second-derivative error for trapezoidal quadrature

The oriented one-panel trapezoidal approximation is
`(b - a) / 2 * (f a + f b)`. For a function with first and second derivatives
on the unordered closed interval, and interval-integrable first and second
derivatives, its signed error has the exact Peano-kernel representation

`trapezoid f a b - ∫ x in a..b, f x = ∫ x in a..b, trapezoidalKernel a b x * f'' x`,

where `trapezoidalKernel a b x = (x - a) * (b - x) / 2`. On an interval with
`a ≤ b`, a uniform bound `|f'' x| ≤ M` therefore gives the standard error bound
`M * (b - a) ^ 3 / 12`.

No continuity or boundedness of the second derivative is assumed beyond the
explicit pointwise derivative, integrability, and bound hypotheses.
-/

namespace GeoLean.Numerics.TrapezoidalError

open MeasureTheory Set
open scoped Interval

/-- The oriented one-panel trapezoidal approximation. -/
noncomputable def trapezoid (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) / 2 * (f a + f b)

/-- The nonnegative Peano kernel for trapezoidal quadrature on `Icc a b` when
`a ≤ b`. The definition also supports the oriented identity when `b < a`. -/
noncomputable def trapezoidalKernel (a b x : ℝ) : ℝ :=
  (x - a) * (b - x) / 2

private noncomputable def kernelDeriv (a b x : ℝ) : ℝ :=
  (a + b - 2 * x) / 2

private theorem hasDerivAt_kernel (a b x : ℝ) :
    HasDerivAt (trapezoidalKernel a b) (kernelDeriv a b x) x := by
  unfold trapezoidalKernel kernelDeriv
  convert (((hasDerivAt_id x).sub_const a).mul
    ((hasDerivAt_const x b).sub (hasDerivAt_id x))).div_const 2 using 1
  simp only [id_eq, Pi.sub_apply]
  ring

private theorem hasDerivAt_kernelDeriv (a b x : ℝ) :
    HasDerivAt (kernelDeriv a b) (-1) x := by
  unfold kernelDeriv
  convert (((hasDerivAt_const x (a + b)).sub
    ((hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x))).div_const 2) using 1
  all_goals norm_num

private theorem kernelDeriv_intervalIntegrable (a b : ℝ) :
    IntervalIntegrable (kernelDeriv a b) volume a b := by
  apply Continuous.intervalIntegrable
  unfold kernelDeriv
  fun_prop

/-- Exact integral of the trapezoidal Peano kernel over its oriented interval. -/
theorem integral_trapezoidalKernel (a b : ℝ) :
    (∫ x in a..b, trapezoidalKernel a b x) = (b - a) ^ 3 / 12 := by
  let F : ℝ → ℝ := fun x => -x ^ 3 / 6 + (a + b) * x ^ 2 / 4 - a * b * x / 2
  have hF (x : ℝ) : HasDerivAt F (trapezoidalKernel a b x) x := by
    unfold F trapezoidalKernel
    convert (((hasDerivAt_id x).pow 3).neg.div_const 6).add
      ((((hasDerivAt_const x (a + b)).mul ((hasDerivAt_id x).pow 2)).div_const 4).sub
        (((hasDerivAt_const x (a * b)).mul (hasDerivAt_id x)).div_const 2)) using 1
    · funext y
      simp only [id_eq, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
      ring
    · simp only [id_eq, Pi.pow_apply]
      ring
  have hcont : Continuous (trapezoidalKernel a b) := by
    unfold trapezoidalKernel
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hF x) (hcont.intervalIntegrable a b)]
  dsimp only [F]
  ring

/-- **Exact general trapezoidal remainder.** If `f'` and `f''` are derivatives
on the unordered closed interval and are interval-integrable, the signed
trapezoid-minus-integral error is the integral of `f''` against the Peano
kernel. No ordering of the endpoints is required. -/
theorem trapezoid_sub_integral_eq_integral_kernel_mul
    (f f' f'' : ℝ → ℝ) (a b : ℝ)
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ [[a, b]], HasDerivAt f' (f'' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b) :
    trapezoid f a b - (∫ x in a..b, f x) =
      ∫ x in a..b, trapezoidalKernel a b x * f'' x := by
  have hparts₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_kernel a b x) hf'
    (kernelDeriv_intervalIntegrable a b) hf''_int
  have hparts₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hasDerivAt_kernelDeriv a b x) hf
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ => (-1 : ℝ)) volume a b)
    hf'_int
  have hconst : (∫ x in a..b, (-1 : ℝ) * f x) = -(∫ x in a..b, f x) := by
    simp only [neg_mul, one_mul, intervalIntegral.integral_neg]
  rw [hconst] at hparts₂
  have hka : trapezoidalKernel a b a = 0 := by simp [trapezoidalKernel]
  have hkb : trapezoidalKernel a b b = 0 := by simp [trapezoidalKernel]
  rw [hkb, hka] at hparts₁
  simp only [zero_mul, sub_zero, kernelDeriv] at hparts₁
  simp only [kernelDeriv] at hparts₂
  rw [hparts₁, hparts₂]
  unfold trapezoid
  ring

/-- **Standard second-derivative trapezoidal error bound.** On an ordered
interval, if `|f'' x| ≤ M` throughout `Icc a b`, then the absolute signed error
is at most `M * (b - a) ^ 3 / 12`. -/
theorem abs_trapezoid_sub_integral_le
    (f f' f'' : ℝ → ℝ) (a b M : ℝ) (hab : a ≤ b)
    (hf : ∀ x ∈ [[a, b]], HasDerivAt f (f' x) x)
    (hf' : ∀ x ∈ [[a, b]], HasDerivAt f' (f'' x) x)
    (hf'_int : IntervalIntegrable f' volume a b)
    (hf''_int : IntervalIntegrable f'' volume a b)
    (hf''_bound : ∀ x ∈ Icc a b, |f'' x| ≤ M) :
    |trapezoid f a b - (∫ x in a..b, f x)| ≤ M * (b - a) ^ 3 / 12 := by
  rw [trapezoid_sub_integral_eq_integral_kernel_mul f f' f'' a b hf hf' hf'_int hf''_int]
  have hkernel_nonneg (x : ℝ) (hx : x ∈ Icc a b) : 0 ≤ trapezoidalKernel a b x := by
    unfold trapezoidalKernel
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) (by norm_num)
  have hpointwise (x : ℝ) (hx : x ∈ Ioc a b) :
      ‖trapezoidalKernel a b x * f'' x‖ ≤ M * trapezoidalKernel a b x := by
    have hk := hkernel_nonneg x (Ioc_subset_Icc_self hx)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hk]
    nlinarith [hf''_bound x (Ioc_subset_Icc_self hx)]
  have hmajorant : IntervalIntegrable
      (fun x => M * trapezoidalKernel a b x) volume a b := by
    apply Continuous.intervalIntegrable
    unfold trapezoidalKernel
    fun_prop
  calc
    |∫ x in a..b, trapezoidalKernel a b x * f'' x|
        ≤ ∫ x in a..b, M * trapezoidalKernel a b x := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_of_norm_le hab
              (Filter.Eventually.of_forall hpointwise) hmajorant
    _ = M * (b - a) ^ 3 / 12 := by
          rw [intervalIntegral.integral_const_mul, integral_trapezoidalKernel]
          ring

#print axioms trapezoid
#print axioms trapezoidalKernel
#print axioms integral_trapezoidalKernel
#print axioms trapezoid_sub_integral_eq_integral_kernel_mul
#print axioms abs_trapezoid_sub_integral_le

end GeoLean.Numerics.TrapezoidalError
