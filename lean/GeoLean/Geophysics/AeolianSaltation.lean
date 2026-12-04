import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Algebraic checks for the steady, splash-dominated saltation closure used in
Earth Challenge source DP1411 (Martin and Kok, 2017). These statements concern
the stated approximation, not empirical agreement or the validity of its
homogeneous, steady-flow assumptions at a field site.

The excess horizontal stress is `max (tau - tauImpact) 0`. A collision mass
rate `M` and horizontal grain speed `V` transfer momentum at rate
`M * V * (1 - e)`. A mobile layer contains mass `M * tHop`, yielding horizontal
mass flux `(M * tHop) * V` (kg m⁻¹ s⁻¹). This module proves that the simulator's
closed flux law follows from those relations and remains nonnegative in the
declared physical parameter range.
-/

namespace GeoLean.Geophysics

def saltationExcessStress (tau tauImpact : ℝ) : ℝ := max (tau - tauImpact) 0

noncomputable def saltationHopTime (hopHeight gravity : ℝ) : ℝ :=
  Real.sqrt (8 * hopHeight / gravity)

theorem saltationHopTime_nonnegative (hopHeight gravity : ℝ) :
    0 ≤ saltationHopTime hopHeight gravity := by
  exact Real.sqrt_nonneg _

theorem saltationHopTime_sq
    {hopHeight gravity : ℝ} (hh : 0 ≤ hopHeight) (hg : 0 < gravity) :
    saltationHopTime hopHeight gravity ^ 2 = 8 * hopHeight / gravity := by
  unfold saltationHopTime
  exact Real.sq_sqrt (div_nonneg (by positivity) (le_of_lt hg))

noncomputable def saltationFlux
    (tau tauImpact hopTime restitution : ℝ) : ℝ :=
  saltationExcessStress tau tauImpact * hopTime / (1 - restitution)

theorem saltationExcessStress_nonnegative (tau tauImpact : ℝ) :
    0 ≤ saltationExcessStress tau tauImpact := by
  simp [saltationExcessStress]

theorem saltationExcessStress_zero_below_threshold
    {tau tauImpact : ℝ} (h : tau ≤ tauImpact) :
    saltationExcessStress tau tauImpact = 0 := by
  simp [saltationExcessStress, sub_nonpos.mpr h]

theorem saltationFlux_zero_below_threshold
    {tau tauImpact hopTime restitution : ℝ} (h : tau ≤ tauImpact) :
    saltationFlux tau tauImpact hopTime restitution = 0 := by
  simp [saltationFlux, saltationExcessStress_zero_below_threshold h]

theorem saltationFlux_nonnegative
    {tau tauImpact hopTime restitution : ℝ}
    (ht : 0 ≤ hopTime) (he : restitution < 1) :
    0 ≤ saltationFlux tau tauImpact hopTime restitution := by
  unfold saltationFlux
  exact div_nonneg
    (mul_nonneg (saltationExcessStress_nonnegative tau tauImpact) ht)
    (le_of_lt (sub_pos.mpr he))

/- The mobile-layer and momentum equations imply the closed flux law. -/
theorem saltationFlux_from_momentum
    {tau tauImpact hopTime restitution collisionRate grainSpeed : ℝ}
    (he : restitution < 1)
    (hmomentum : saltationExcessStress tau tauImpact =
      collisionRate * grainSpeed * (1 - restitution)) :
    saltationFlux tau tauImpact hopTime restitution =
      (collisionRate * hopTime) * grainSpeed := by
  unfold saltationFlux
  rw [hmomentum]
  have hden : 1 - restitution ≠ 0 := ne_of_gt (sub_pos.mpr he)
  field_simp

theorem saltationFlux_zero_excess
    (tauImpact hopTime restitution : ℝ) :
    saltationFlux tauImpact tauImpact hopTime restitution = 0 := by
  simp [saltationFlux, saltationExcessStress]

end GeoLean.Geophysics
