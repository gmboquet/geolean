import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Trapezoidal quadrature of affine and quadratic polynomials

For real endpoints `a` and `b`, the (oriented) trapezoidal approximation is
`(b - a) / 2 * (f a + f b)`. It is exact for every affine polynomial. For
`f x = c0 + c1 * x + c2 * x ^ 2`, the signed trapezoid-minus-integral error is
exactly `c2 * (b - a) ^ 3 / 6`, and its absolute value is bounded by
`|c2| * |b - a| ^ 3 / 6`.

The proofs use oriented interval integrals, so no ordering of `a` and `b` is
required. All polynomial interval-integrability obligations are discharged by
continuity. These results are polynomial-specific: they do not assert a general
twice-differentiable trapezoidal-rule error theorem, source-paper validation, or
unconditional stability.
-/

namespace GeoLean.Numerics.TrapezoidalPolynomialError

open MeasureTheory
open scoped Interval

/-- The trapezoidal rule is exact on every real affine polynomial, over an
arbitrary oriented interval. -/
theorem trapezoid_affine_exact (a b c0 c1 : ℝ) :
    (b - a) / 2 * ((c0 + c1 * a) + (c0 + c1 * b)) =
      ∫ x in a..b, c0 + c1 * x := by
  have hlinear : IntervalIntegrable (fun x : ℝ => c1 * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hlinear,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
  simp only [smul_eq_mul]
  ring

/-- For a real quadratic polynomial, the signed trapezoid-minus-integral error
is exactly `c2 * (b - a) ^ 3 / 6`, over an arbitrary oriented interval. -/
theorem trapezoid_quadratic_error (a b c0 c1 c2 : ℝ) :
    (b - a) / 2 *
        ((c0 + c1 * a + c2 * a ^ 2) + (c0 + c1 * b + c2 * b ^ 2)) -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2) =
        c2 * (b - a) ^ 3 / 6 := by
  have hlinear : IntervalIntegrable (fun x : ℝ => c1 * x) volume a b :=
    (continuous_const.mul continuous_id).intervalIntegrable _ _
  have hsquare : IntervalIntegrable (fun x : ℝ => c2 * x ^ 2) volume a b :=
    (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add
      (IntervalIntegrable.add intervalIntegrable_const hlinear) hsquare,
    intervalIntegral.integral_add intervalIntegrable_const hlinear,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  simp only [smul_eq_mul]
  ring

/-- The absolute quadratic trapezoid-minus-integral error is at most
`|c2| * |b - a| ^ 3 / 6`. This bound is polynomial-specific. -/
theorem abs_trapezoid_quadratic_error_le (a b c0 c1 c2 : ℝ) :
    |(b - a) / 2 *
        ((c0 + c1 * a + c2 * a ^ 2) + (c0 + c1 * b + c2 * b ^ 2)) -
      (∫ x in a..b, c0 + c1 * x + c2 * x ^ 2)| ≤
        |c2| * |b - a| ^ 3 / 6 := by
  rw [trapezoid_quadratic_error, abs_div, abs_mul, abs_pow]
  norm_num

#print axioms trapezoid_affine_exact
#print axioms trapezoid_quadratic_error
#print axioms abs_trapezoid_quadratic_error_le

end GeoLean.Numerics.TrapezoidalPolynomialError
