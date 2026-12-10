import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Simpson quadrature of cubic and quartic polynomials

For real endpoints `a` and `b`, Simpson's rule uses the midpoint `(a + b) / 2`
and the oriented weight `(b - a) / 6`. It is exact for every polynomial of
degree at most three. For `f x = c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 +
c4 * x ^ 4`, the signed Simpson-minus-integral error is exactly
`c4 * (b - a) ^ 5 / 120`.

The proofs use oriented interval integrals, so no ordering of `a` and `b` is
required. All polynomial interval-integrability obligations are discharged by
continuity. These results are polynomial-specific: they do not assert a general
four-times-differentiable Simpson-rule error theorem, source-paper validation,
or unconditional stability.
-/

namespace GeoLean.Numerics.SimpsonPolynomialError

open MeasureTheory
open scoped Interval

/-- Simpson's rule on a real oriented interval, using the midpoint
`(a + b) / 2`. -/
noncomputable def simpson (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (b - a) / 6 * (f a + 4 * f ((a + b) / 2) + f b)

/-- Simpson's rule is exact on every real cubic polynomial, over an arbitrary
oriented interval. This includes all polynomials of degree at most three. -/
theorem simpson_cubic_exact (a b c0 c1 c2 c3 : ℝ) :
    simpson (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3) a b =
      ∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 := by
  have hlinear : IntervalIntegrable (fun x : ℝ => c1 * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hsquare : IntervalIntegrable (fun x : ℝ => c2 * x ^ 2) volume a b :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have hcube : IntervalIntegrable (fun x : ℝ => c3 * x ^ 3) volume a b :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable _ _
  rw [simpson, intervalIntegral.integral_add
      (IntervalIntegrable.add
        (IntervalIntegrable.add intervalIntegrable_const hlinear) hsquare) hcube,
    intervalIntegral.integral_add
      (IntervalIntegrable.add intervalIntegrable_const hlinear) hsquare,
    intervalIntegral.integral_add intervalIntegrable_const hlinear,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_id, integral_pow]
  simp only [smul_eq_mul, integral_pow]
  ring

/-- Simpson's rule is exact on every real affine polynomial. -/
theorem simpson_affine_exact (a b c0 c1 : ℝ) :
    simpson (fun x => c0 + c1 * x) a b = ∫ x in a..b, c0 + c1 * x := by
  simpa using simpson_cubic_exact a b c0 c1 0 0

/-- Simpson's rule is exact on every real constant function. -/
theorem simpson_constant_exact (a b c0 : ℝ) :
    simpson (fun _ => c0) a b = ∫ _x in a..b, c0 := by
  simpa using simpson_affine_exact a b c0 0

/-- For a real quartic polynomial, the signed Simpson-minus-integral error is
exactly `c4 * (b - a) ^ 5 / 120`, over an arbitrary oriented interval. -/
theorem simpson_quartic_error (a b c0 c1 c2 c3 c4 : ℝ) :
    simpson (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a b -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) =
        c4 * (b - a) ^ 5 / 120 := by
  have hlinear : IntervalIntegrable (fun x : ℝ => c1 * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hsquare : IntervalIntegrable (fun x : ℝ => c2 * x ^ 2) volume a b :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  have hcube : IntervalIntegrable (fun x : ℝ => c3 * x ^ 3) volume a b :=
    (continuous_const.mul (continuous_id.pow 3)).intervalIntegrable _ _
  have hquartic : IntervalIntegrable (fun x : ℝ => c4 * x ^ 4) volume a b :=
    (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable _ _
  rw [simpson, intervalIntegral.integral_add
      (IntervalIntegrable.add
        (IntervalIntegrable.add
          (IntervalIntegrable.add intervalIntegrable_const hlinear) hsquare) hcube)
      hquartic,
    intervalIntegral.integral_add
      (IntervalIntegrable.add
        (IntervalIntegrable.add intervalIntegrable_const hlinear) hsquare) hcube,
    intervalIntegral.integral_add
      (IntervalIntegrable.add intervalIntegrable_const hlinear) hsquare,
    intervalIntegral.integral_add intervalIntegrable_const hlinear,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  simp only [smul_eq_mul, integral_pow]
  ring

/-- The absolute quartic Simpson-minus-integral error is exactly
`|c4| * |b - a| ^ 5 / 120`. This identity is polynomial-specific. -/
theorem abs_simpson_quartic_error (a b c0 c1 c2 c3 c4 : ℝ) :
    |simpson (fun x => c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4) a b -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2 + c3 * x ^ 3 + c4 * x ^ 4)| =
        |c4| * |b - a| ^ 5 / 120 := by
  rw [simpson_quartic_error, abs_div, abs_mul, abs_pow]
  norm_num

#print axioms simpson
#print axioms simpson_cubic_exact
#print axioms simpson_affine_exact
#print axioms simpson_constant_exact
#print axioms simpson_quartic_error
#print axioms abs_simpson_quartic_error

end GeoLean.Numerics.SimpsonPolynomialError
