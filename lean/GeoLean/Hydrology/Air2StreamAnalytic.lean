import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Printed frozen piecewise-forcing solution for air2stream

Supplement Eqs. (24)--(25) of Toffolon and Piccolroaz (2015) consider constant
coefficients after an abrupt forcing change, with initial equilibrium
`T(0)=A0/A3` and thermal inertia `D=delta+DeltaDelta`.  Under the printed
nonzero denominators, the displayed exponential is proved to satisfy that
initial condition and ODE exactly.  This is not a solution for time-varying
discharge, an RK4 approximation, or a full-system convergence theorem.
-/

namespace GeoLean.Hydrology.Air2StreamAnalytic

noncomputable section

/-- Supplement Eq. (25), with `D=delta+DeltaDelta`. -/
def piecewiseSolution (A0 ΔA A3 D t : ℝ) : ℝ :=
  A0 / A3 + (ΔA / A3) * (1 - Real.exp (-A3 * t / D))

theorem piecewiseSolution_initial (A0 ΔA A3 D : ℝ) :
    piecewiseSolution A0 ΔA A3 D 0 = A0 / A3 := by
  simp [piecewiseSolution]

theorem piecewiseSolution_hasDerivAt (A0 ΔA A3 D t : ℝ) (hA3 : A3 ≠ 0) :
    HasDerivAt (piecewiseSolution A0 ΔA A3 D)
      (ΔA / D * Real.exp (-A3 * t / D)) t := by
  have hexponent : HasDerivAt (fun s : ℝ => -A3 * s / D) (-A3 / D) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul (-A3)).div_const D
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-A3 * s / D))
      (Real.exp (-A3 * t / D) * (-A3 / D)) t := hexponent.exp
  have hmain := (hasDerivAt_const t (A0 / A3)).add
    (((hasDerivAt_const t (1 : ℝ)).sub hexp).const_mul (ΔA / A3))
  convert hmain using 1
  field_simp [hA3]
  ring

/-- The printed formula solves the frozen piecewise equation with its printed
initial-equilibrium condition. -/
theorem piecewiseSolution_satisfies_ode
    (A0 ΔA A3 D t : ℝ) (hA3 : A3 ≠ 0) (hD : D ≠ 0) :
    HasDerivAt (piecewiseSolution A0 ΔA A3 D)
      ((A0 + ΔA - A3 * piecewiseSolution A0 ΔA A3 D t) / D) t := by
  have hderivative := piecewiseSolution_hasDerivAt A0 ΔA A3 D t hA3
  convert hderivative using 1
  unfold piecewiseSolution
  field_simp [hA3, hD]
  ring

/-- The residual of supplement Eq. (24) vanishes for the displayed solution. -/
theorem piecewiseSolution_balance
    (A0 ΔA A3 D t : ℝ) (hA3 : A3 ≠ 0) (hD : D ≠ 0) :
    D * (ΔA / D * Real.exp (-A3 * t / D)) =
      A0 + ΔA - A3 * piecewiseSolution A0 ΔA A3 D t := by
  have hformula := piecewiseSolution_hasDerivAt A0 ΔA A3 D t hA3
  have hode := piecewiseSolution_satisfies_ode A0 ΔA A3 D t hA3 hD
  have hmul := (eq_div_iff hD).mp (hformula.unique hode)
  simpa only [mul_comm] using hmul

#print axioms piecewiseSolution
#print axioms piecewiseSolution_initial
#print axioms piecewiseSolution_hasDerivAt
#print axioms piecewiseSolution_satisfies_ode
#print axioms piecewiseSolution_balance

end

end GeoLean.Hydrology.Air2StreamAnalytic
