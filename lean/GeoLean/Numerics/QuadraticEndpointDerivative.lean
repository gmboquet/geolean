import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Recover the signed derivative of a quadratic from three exact ordinates.
The endpoint checks then cover the diagonal of a scalar Euler update on a
normalized state interval. -/

namespace GeoLean.Numerics.QuadraticEndpointDerivative

noncomputable section

def quadratic (a b c s : ℝ) : ℝ := a + b * s + c * s ^ 2

/-- Recover the negative derivative at zero from the ordinates at zero,
one half and one. -/
def leftLoss (f : ℝ → ℝ) : ℝ := 3 * f 0 - 4 * f (1 / 2) + f 1

/-- Recover the negative derivative at one from the same three ordinates. -/
def rightLoss (f : ℝ → ℝ) : ℝ := -f 0 + 4 * f (1 / 2) - 3 * f 1

theorem quadratic_hasDerivAt (a b c s : ℝ) :
    HasDerivAt (quadratic a b c) (b + 2 * c * s) s := by
  have h := ((hasDerivAt_const s a).fun_add ((hasDerivAt_id s).const_mul b)).fun_add
    (((hasDerivAt_id s).fun_pow 2).const_mul c)
  convert h using 1 <;> norm_num [quadratic, id_eq] <;> ring

/-- The weights are nonnegative when the normalized state lies in zero to one. -/
theorem negative_deriv_interpolate (a b c s : ℝ) :
    -deriv (quadratic a b c) s =
      (1 - s) * leftLoss (quadratic a b c) + s * rightLoss (quadratic a b c) := by
  rw [(quadratic_hasDerivAt a b c s).deriv]
  unfold leftLoss rightLoss quadratic
  ring

theorem negative_deriv_zero (a b c : ℝ) :
    -deriv (quadratic a b c) 0 = leftLoss (quadratic a b c) := by
  simpa using negative_deriv_interpolate a b c 0

theorem negative_deriv_one (a b c : ℝ) :
    -deriv (quadratic a b c) 1 = rightLoss (quadratic a b c) := by
  simpa using negative_deriv_interpolate a b c 1

/-- A constant loss and a fixed conversion from normalized coordinate to state
preserve interpolation of the Euler diagonal. -/
theorem euler_diagonal_nonnegative (a b c h scale loss s : ℝ)
    (lower : 0 ≤ s) (upper : s ≤ 1)
    (left : h * (scale * leftLoss (quadratic a b c) + loss) ≤ 1)
    (right : h * (scale * rightLoss (quadratic a b c) + loss) ≤ 1) :
    0 ≤ 1 - h * (scale * (-deriv (quadratic a b c) s) + loss) := by
  rw [negative_deriv_interpolate]
  calc
    0 ≤ (1 - s) * (1 - h * (scale * leftLoss (quadratic a b c) + loss)) +
        s * (1 - h * (scale * rightLoss (quadratic a b c) + loss)) :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr upper) (sub_nonneg.mpr left))
        (mul_nonneg lower (sub_nonneg.mpr right))
    _ = 1 - h * (scale * ((1 - s) * leftLoss (quadratic a b c) +
        s * rightLoss (quadratic a b c)) + loss) := by ring

/-- The derivative of an Euler update in the original state coordinate. -/
theorem euler_hasDerivAt (a b c h scale loss x : ℝ) :
    HasDerivAt (fun y => y + h * (quadratic a b c (scale * y) - loss * y))
      (1 - h * (scale * (-deriv (quadratic a b c) (scale * x)) + loss)) x := by
  have normalized : HasDerivAt (fun y => scale * y) scale x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul scale
  have response := (quadratic_hasDerivAt a b c (scale * x)).comp x normalized
  have linearLoss := (hasDerivAt_id x).const_mul loss
  have updated := (hasDerivAt_id x).fun_add ((response.fun_sub linearLoss).const_mul h)
  rw [(quadratic_hasDerivAt a b c (scale * x)).deriv]
  convert updated using 1 <;> simp [id_eq, Function.comp_def] <;> ring

theorem euler_update_deriv_nonnegative (a b c h scale loss x : ℝ)
    (lower : 0 ≤ scale * x) (upper : scale * x ≤ 1)
    (left : h * (scale * leftLoss (quadratic a b c) + loss) ≤ 1)
    (right : h * (scale * rightLoss (quadratic a b c) + loss) ≤ 1) :
    0 ≤ deriv (fun y => y + h * (quadratic a b c (scale * y) - loss * y)) x := by
  rw [(euler_hasDerivAt a b c h scale loss x).deriv]
  exact euler_diagonal_nonnegative a b c h scale loss (scale * x) lower upper left right

end

end GeoLean.Numerics.QuadraticEndpointDerivative
