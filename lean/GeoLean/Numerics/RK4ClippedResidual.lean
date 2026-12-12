import GeoLean.Numerics.ExplicitEulerResidual
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-!
# One-step classical RK4 residual with terminal zero-floor clipping

The four stages below are the classical fourth-order Runge--Kutta stages, with
stage times `t`, `t+h/2`, and `t+h`.  The clipping operation is deliberately
applied only to the completed step.  This is one explicit numerical semantics,
not a claim that a source using RK4 chose the same stage forcing or clipping
placement.

The residual theorem compares one RK4 step with an exact trajectory.  The
error results use only the stated local defect or stage-error hypotheses; no
stability, global convergence, observational, or replay conclusion is inferred.
The imported Euler module supplies the same FTC interval-integral pattern, but
none of its Euler error bounds is reused as an RK4 bound.
-/

namespace GeoLean.Numerics.RK4ClippedResidual

open MeasureTheory Set
open scoped Interval

noncomputable section

/-- A step assembled from four already evaluated RK4 slopes. -/
def rk4StepFromSlopes (y h k₁ k₂ k₃ k₄ : ℝ) : ℝ :=
  y + h * (k₁ + 2 * k₂ + 2 * k₃ + k₄) / 6

/-- The classical four-stage Runge--Kutta step for a nonautonomous scalar ODE. -/
def rk4Step (f : ℝ → ℝ → ℝ) (t h y : ℝ) : ℝ :=
  let k₁ := f t y
  let k₂ := f (t + h / 2) (y + h * k₁ / 2)
  let k₃ := f (t + h / 2) (y + h * k₂ / 2)
  let k₄ := f (t + h) (y + h * k₃)
  rk4StepFromSlopes y h k₁ k₂ k₃ k₄

/-- Exact-endpoint-minus-computed-step local defect. -/
def rk4LocalDefect (y : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t h : ℝ) : ℝ :=
  y (t + h) - rk4Step f t h (y t)

/-- The nonsmooth zero-degree floor, represented without a case split. -/
def zeroFloor (x : ℝ) : ℝ := max 0 x

/-- Terminal-output clipping of a completed RK4 step. -/
def clippedRK4Step (f : ℝ → ℝ → ℝ) (t h y : ℝ) : ℝ :=
  zeroFloor (rk4Step f t h y)

theorem rk4Step_eq_fromSlopes (f : ℝ → ℝ → ℝ) (t h y : ℝ) :
    rk4Step f t h y =
      let k₁ := f t y
      let k₂ := f (t + h / 2) (y + h * k₁ / 2)
      let k₃ := f (t + h / 2) (y + h * k₂ / 2)
      let k₄ := f (t + h) (y + h * k₃)
      rk4StepFromSlopes y h k₁ k₂ k₃ k₄ := rfl

theorem rk4Step_constant (c t h y : ℝ) :
    rk4Step (fun _ _ => c) t h y = y + h * c := by
  unfold rk4Step rk4StepFromSlopes
  ring

theorem zeroFloor_nonneg (x : ℝ) : 0 ≤ zeroFloor x := le_max_left _ _

theorem zeroFloor_of_nonneg {x : ℝ} (hx : 0 ≤ x) : zeroFloor x = x := max_eq_right hx

theorem zeroFloor_of_nonpos {x : ℝ} (hx : x ≤ 0) : zeroFloor x = 0 := max_eq_left hx

theorem abs_zeroFloor_sub_zeroFloor_le (x z : ℝ) :
    |zeroFloor x - zeroFloor z| ≤ |x - z| := by
  have h := (LipschitzWith.id.const_max (0 : ℝ)).dist_le_mul x z
  simpa [zeroFloor, Real.dist_eq, NNReal.coe_one, one_mul] using h

/-- The RK4 local defect is the exact derivative integral minus the weighted
sum of the four actual stage slopes. -/
theorem rk4LocalDefect_eq_integral_sub_slopes
    (y : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t h : ℝ)
    (hode : ∀ s ∈ uIcc t (t + h), HasDerivAt y (f s (y s)) s)
    (hint : IntervalIntegrable (fun s => f s (y s)) volume t (t + h)) :
    rk4LocalDefect y f t h =
      (∫ s in t..t + h, f s (y s)) -
        h * (f t (y t) +
          2 * f (t + h / 2) (y t + h * f t (y t) / 2) +
          2 * f (t + h / 2)
            (y t + h * f (t + h / 2) (y t + h * f t (y t) / 2) / 2) +
          f (t + h)
            (y t + h * f (t + h / 2)
              (y t + h * f (t + h / 2) (y t + h * f t (y t) / 2) / 2))) / 6 := by
  have hftc : ∫ s in t..t + h, f s (y s) = y (t + h) - y t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hode hint
  unfold rk4LocalDefect rk4Step rk4StepFromSlopes
  dsimp only
  rw [hftc]
  ring

/-- Clipping the terminal state does not increase error against a nonnegative
exact endpoint.  The premise is an error bound for the *unclipped RK4* step. -/
theorem abs_exact_sub_clippedRK4Step_le
    (y : ℝ → ℝ) (f : ℝ → ℝ → ℝ) (t h ε : ℝ)
    (hexact : 0 ≤ y (t + h))
    (hdefect : |rk4LocalDefect y f t h| ≤ ε) :
    |y (t + h) - clippedRK4Step f t h (y t)| ≤ ε := by
  rw [← zeroFloor_of_nonneg hexact]
  exact (abs_zeroFloor_sub_zeroFloor_le _ _).trans hdefect

/-- Four stage-slope errors and the initial-state error bound the difference
of two RK4 updates.  This is a one-step error-propagation identity, not a
fourth-order local-truncation estimate. -/
theorem abs_rk4StepFromSlopes_sub_le
    (y z h k₁ k₂ k₃ k₄ l₁ l₂ l₃ l₄ : ℝ) :
    |rk4StepFromSlopes y h k₁ k₂ k₃ k₄ -
      rk4StepFromSlopes z h l₁ l₂ l₃ l₄| ≤
      |y - z| + |h| / 6 *
        (|k₁ - l₁| + 2 * |k₂ - l₂| + 2 * |k₃ - l₃| + |k₄ - l₄|) := by
  have hnonneg : 0 ≤ |h| / 6 := div_nonneg (abs_nonneg _) (by norm_num)
  have hid : rk4StepFromSlopes y h k₁ k₂ k₃ k₄ -
      rk4StepFromSlopes z h l₁ l₂ l₃ l₄ =
      (y - z) + h / 6 * ((k₁ - l₁) + 2 * (k₂ - l₂) +
        2 * (k₃ - l₃) + (k₄ - l₄)) := by
    unfold rk4StepFromSlopes
    ring
  rw [hid]
  calc
    |(y - z) + h / 6 * ((k₁ - l₁) + 2 * (k₂ - l₂) +
        2 * (k₃ - l₃) + (k₄ - l₄))| ≤
        |y - z| + |h / 6 * ((k₁ - l₁) + 2 * (k₂ - l₂) +
          2 * (k₃ - l₃) + (k₄ - l₄))| := abs_add_le _ _
    _ = |y - z| + |h| / 6 * |(k₁ - l₁) + 2 * (k₂ - l₂) +
          2 * (k₃ - l₃) + (k₄ - l₄)| := by rw [abs_mul, abs_div]; norm_num
    _ ≤ |y - z| + |h| / 6 *
          (|k₁ - l₁| + 2 * |k₂ - l₂| + 2 * |k₃ - l₃| + |k₄ - l₄|) := by
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ hnonneg
      calc
        |(k₁ - l₁) + 2 * (k₂ - l₂) + 2 * (k₃ - l₃) + (k₄ - l₄)| ≤
            |k₁ - l₁| + |2 * (k₂ - l₂)| + |2 * (k₃ - l₃)| + |k₄ - l₄| := by
          exact (abs_add_le _ _).trans (add_le_add_right
            ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)) _)
        _ = |k₁ - l₁| + 2 * |k₂ - l₂| + 2 * |k₃ - l₃| + |k₄ - l₄| := by
          rw [abs_mul, abs_mul]
          norm_num

#print axioms rk4StepFromSlopes
#print axioms rk4Step
#print axioms rk4LocalDefect
#print axioms zeroFloor
#print axioms clippedRK4Step
#print axioms rk4Step_eq_fromSlopes
#print axioms rk4Step_constant
#print axioms zeroFloor_nonneg
#print axioms zeroFloor_of_nonneg
#print axioms zeroFloor_of_nonpos
#print axioms abs_zeroFloor_sub_zeroFloor_le
#print axioms rk4LocalDefect_eq_integral_sub_slopes
#print axioms abs_exact_sub_clippedRK4Step_le
#print axioms abs_rk4StepFromSlopes_sub_le

end

end GeoLean.Numerics.RK4ClippedResidual
