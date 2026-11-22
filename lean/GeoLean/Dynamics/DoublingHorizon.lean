import Mathlib.Data.Rat.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic

/-! Distinct exact trajectory, law and finite-window targets on the unit circle. -/
namespace GeoLean.Dynamics.DoublingHorizon

open Function Set

attribute [local instance] Real.fact_zero_lt_one

/-- The normalized doubling map is multiplication by two modulo a unit turn. -/
noncomputable def advance (angle : UnitAddCircle) : UnitAddCircle := (2 : ℕ) • angle

/-- The specified observable is the canonical scalar angle in `[0,1)`. -/
noncomputable def angle (point : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco 1 0 point : ℝ)

theorem angle_real (point : ℝ) : angle (point : UnitAddCircle) = Int.fract point := by
  change (AddCircle.equivIco 1 0 (QuotientAddGroup.mk point) : ℝ) = Int.fract point
  simp

theorem angle_measurable : Measurable angle := by
  exact measurable_subtype_coe.comp (AddCircle.measurableEquivIco 1 0).measurable

theorem advance_real (point : ℝ) :
    advance (point : UnitAddCircle) = (↑(2 * point) : UnitAddCircle) := by
  simp only [advance, ← AddCircle.coe_nsmul, nsmul_eq_mul, Nat.cast_ofNat]

def advanceRational (point : ℚ) : ℚ := Int.fract (2 * point)

theorem rational_advance_exact (point : ℚ) :
    ((advanceRational point : ℚ) : ℝ) = angle (advance ((point : ℝ) : UnitAddCircle)) := by
  rw [advance_real, angle_real]
  simp only [advanceRational, Rat.cast_fract, Rat.cast_mul, Rat.cast_ofNat]

theorem rational_advance_circle (point : ℚ) :
    (((advanceRational point : ℚ) : ℝ) : UnitAddCircle) = advance ((point : ℝ) : UnitAddCircle) := by
  rw [rational_advance_exact, advance_real, angle_real, AddCircle.coe_fract]

theorem rational_orbit_circle (initial : ℚ) (step : ℕ) :
    (((advanceRational^[step] initial : ℚ) : ℝ) : UnitAddCircle) =
      advance^[step] ((initial : ℝ) : UnitAddCircle) := by
  induction step with
  | zero => rfl
  | succ step previous =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rational_advance_circle, previous]

theorem rational_orbit_range {initial : ℚ} (admitted : initial ∈ Ico 0 1) (step : ℕ) :
    advanceRational^[step] initial ∈ Ico 0 1 := by
  cases step with
  | zero => exact admitted
  | succ step =>
    rw [Function.iterate_succ_apply']
    exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

theorem rational_orbit_angle {initial : ℚ} (admitted : initial ∈ Ico 0 1) (step : ℕ) :
    ((advanceRational^[step] initial : ℚ) : ℝ) = angle (advance^[step] ((initial : ℝ) : UnitAddCircle)) := by
  rw [← rational_orbit_circle, angle_real]
  have range := rational_orbit_range admitted step
  exact (Int.fract_eq_self.mpr ⟨by exact_mod_cast range.1, by exact_mod_cast range.2⟩).symm

theorem zero_trajectory (step : ℕ) :
    angle (advance^[step] (0 : UnitAddCircle)) = 0 := by
  have fixed : advance^[step] (0 : UnitAddCircle) = 0 := by
    induction step with
    | zero => rfl
    | succ step previous => simp only [Function.iterate_succ_apply', previous, advance, nsmul_zero]
  rw [fixed]
  rw [← AddCircle.coe_zero, angle_real, Int.fract_zero]

#print axioms angle_real
#print axioms angle_measurable
#print axioms rational_advance_exact
#print axioms rational_orbit_angle
#print axioms zero_trajectory

end GeoLean.Dynamics.DoublingHorizon
