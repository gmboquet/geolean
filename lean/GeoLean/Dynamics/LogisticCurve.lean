import Mathlib

/-!
# Reusable logistic-curve algebra

The curve is the source form `W0 / (1 + a * exp (-b * t))`, not a
probability distribution and not a multi-phase trajectory.  Lean's real
numbers carry no implicit units.  For the mining application, `W0` and the
curve value use a signed length unit, `t` uses days, `b` uses inverse days,
and `a` is dimensionless.  The time-rescaling theorem makes the inverse
time-unit convention explicit.

All division is explicit.  Nonzero-denominator conditions are hypotheses of
the corresponding algebraic results; no physical admissibility or parameter
identifiability is asserted.
-/

namespace GeoLean.Dynamics.LogisticCurve

noncomputable section

/-- Denominator of the printed logistic curve. -/
def logisticDenominator (a b t : ℝ) : ℝ :=
  1 + a * Real.exp (-b * t)

/-- The printed one-phase logistic curve. -/
def logisticCurve (W0 a b t : ℝ) : ℝ :=
  W0 / logisticDenominator a b t

/-- The same curve on the shifted time coordinate `t - t0`. -/
def shiftedLogisticCurve (W0 a b t0 t : ℝ) : ℝ :=
  logisticCurve W0 a b (t - t0)

theorem logisticCurve_def (W0 a b t : ℝ) :
    logisticCurve W0 a b t = W0 / (1 + a * Real.exp (-b * t)) :=
  rfl

theorem shiftedLogisticCurve_def (W0 a b t0 t : ℝ) :
    shiftedLogisticCurve W0 a b t0 t =
      W0 / (1 + a * Real.exp (-b * (t - t0))) :=
  rfl

/-- Exact initial-value algebra: the initial value is generally not zero. -/
theorem logisticCurve_at_zero (W0 a b : ℝ) :
    logisticCurve W0 a b 0 = W0 / (1 + a) := by
  simp [logisticCurve, logisticDenominator]

/-- Exact value at the origin of a shifted logistic trajectory. -/
theorem shiftedLogisticCurve_at_origin (W0 a b t0 : ℝ) :
    shiftedLogisticCurve W0 a b t0 t0 = W0 / (1 + a) := by
  simp [shiftedLogisticCurve, logisticCurve_at_zero]

/-- A nonzero numerator and denominator give a nonzero curve value. -/
theorem logisticCurve_ne_zero {W0 a b t : ℝ}
    (hW0 : W0 ≠ 0) (hdenom : logisticDenominator a b t ≠ 0) :
    logisticCurve W0 a b t ≠ 0 :=
  div_ne_zero hW0 hdenom

/-- The printed zero-initial-value prose is incompatible with the formula
when `W0` and `1 + a` are nonzero. -/
theorem logisticCurve_at_zero_ne_zero {W0 a b : ℝ}
    (hW0 : W0 ≠ 0) (hdenom : 1 + a ≠ 0) :
    logisticCurve W0 a b 0 ≠ 0 := by
  rw [logisticCurve_at_zero]
  exact div_ne_zero hW0 hdenom

/-- Shifted form of the zero-initial-value discrepancy. -/
theorem shiftedLogisticCurve_at_origin_ne_zero {W0 a b t0 : ℝ}
    (hW0 : W0 ≠ 0) (hdenom : 1 + a ≠ 0) :
    shiftedLogisticCurve W0 a b t0 t0 ≠ 0 := by
  rw [shiftedLogisticCurve_at_origin]
  exact div_ne_zero hW0 hdenom

/-- Inversely rescaling rate and time leaves the curve unchanged.  This is
the algebraic content of using inverse-time units for `b`. -/
theorem logisticCurve_time_rescale (W0 a b t s : ℝ) (hs : s ≠ 0) :
    logisticCurve W0 a (b / s) (s * t) = logisticCurve W0 a b t := by
  have hexponent : -(b / s) * (s * t) = -b * t := by
    field_simp [hs]
  simp only [logisticCurve, logisticDenominator, hexponent]

end

end GeoLean.Dynamics.LogisticCurve
