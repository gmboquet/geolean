import GeoLean.Numerics.ClippedIntegralBudget
import Mathlib.Tactic

/-!
# A shared-reference flux with a moving floor

The defect keeps the same nominal closing gap throughout the time integral.
Its monotonicity on the two sides of zero justifies the endpoint and clipped
zero evaluation even if the limiting branch changes over the step.
-/

namespace GeoLean.Numerics.LimitedFluxDefect

open MeasureTheory Set
open scoped Interval

def defect (gap desired floor : ℝ) : ℝ :=
  max (gap + desired) floor - max gap 0

/-- A common nominal floor cancels algebraically. -/
theorem subtract_nominal (u b desired floor : ℝ) :
    max (u + desired) (b + floor) - max u b = defect (u - b) desired floor := by
  have physical : max (u + desired) (b + floor) = max (u - b + desired) floor + b := by
    rw [← max_add_add_right]
    congr 1 <;> ring
  have nominal : max u b = max (u - b) 0 + b := by
    rw [← max_add_add_right]
    congr 1 <;> ring
  rw [physical, nominal, defect]
  ring

theorem below_zero {x y desired floor : ℝ} (ordered : x ≤ y) (nonpositive : y ≤ 0) :
    defect x desired floor ≤ defect y desired floor := by
  unfold defect
  simp only [max_eq_right (ordered.trans nonpositive), max_eq_right nonpositive, sub_zero]
  exact max_le_max (add_le_add_right ordered _) le_rfl

theorem above_zero_form {x desired floor : ℝ} (nonnegative : 0 ≤ x) :
    defect x desired floor = max desired (floor - x) := by
  unfold defect
  rw [max_eq_left nonnegative, max_sub_sub_right]
  congr 1
  ring

theorem above_zero {x y desired floor : ℝ} (nonnegative : 0 ≤ x) (ordered : x ≤ y) :
    defect y desired floor ≤ defect x desired floor := by
  rw [above_zero_form (nonnegative.trans ordered), above_zero_form nonnegative]
  exact max_le_max le_rfl (sub_le_sub_left ordered _)

theorem offsets_ordered {gap desiredLow desiredHigh floorLow floorHigh : ℝ}
    (desiredOrder : desiredLow ≤ desiredHigh) (floorOrder : floorLow ≤ floorHigh) :
    defect gap desiredLow floorLow ≤ defect gap desiredHigh floorHigh := by
  unfold defect
  exact sub_le_sub_right (max_le_max (add_le_add_left desiredOrder _) floorOrder) _

/-- The lower extremum of a time integral occurs at one of the two gap
endpoints. Pointwise minima across different times are unnecessary. -/
theorem time_integral_lower (desired floor : ℝ → ℝ) {lo hi gap a b : ℝ}
    (loGap : lo ≤ gap) (hiGap : gap ≤ hi) (timeOrder : a ≤ b)
    (loInt : IntervalIntegrable (fun t => defect lo (desired t) (floor t)) volume a b)
    (hiInt : IntervalIntegrable (fun t => defect hi (desired t) (floor t)) volume a b)
    (gapInt : IntervalIntegrable (fun t => defect gap (desired t) (floor t)) volume a b) :
    min (∫ t in a..b, defect lo (desired t) (floor t))
        (∫ t in a..b, defect hi (desired t) (floor t)) ≤ (∫ t in a..b, defect gap (desired t) (floor t)) := by
  by_cases negative : gap ≤ 0
  · exact (min_le_left _ _).trans (intervalIntegral.integral_mono_on timeOrder loInt gapInt
      (fun _ _ => below_zero loGap negative))
  · exact (min_le_right _ _).trans (intervalIntegral.integral_mono_on timeOrder hiInt gapInt
      (fun _ _ => above_zero (le_of_lt (lt_of_not_ge negative)) hiGap))

/-- For the upper extremum the same closest-to-zero gap applies at every time. -/
theorem nearest_zero {lo hi gap desired floor : ℝ} (loGap : lo ≤ gap) (hiGap : gap ≤ hi) :
    defect gap desired floor ≤ defect (min hi (max lo 0)) desired floor := by
  have order := loGap.trans hiGap
  by_cases highSide : 0 ≤ lo
  · rw [max_eq_left highSide, min_eq_right order]
    exact above_zero highSide loGap
  by_cases lowSide : hi ≤ 0
  · rw [max_eq_right (le_of_lt (lt_of_not_ge highSide)), min_eq_left lowSide]
    exact below_zero hiGap lowSide
  rw [max_eq_right (le_of_lt (lt_of_not_ge highSide)), min_eq_right (le_of_lt (lt_of_not_ge lowSide))]
  rcases le_total gap 0 with below | above
  · exact below_zero below le_rfl
  · exact above_zero le_rfl above

/-- The pointwise gap maximizer is common across the complete time support. -/
theorem time_integral_upper (desired floor : ℝ → ℝ) {lo hi gap a b : ℝ}
    (loGap : lo ≤ gap) (hiGap : gap ≤ hi) (timeOrder : a ≤ b)
    (gapInt : IntervalIntegrable (fun t => defect gap (desired t) (floor t)) volume a b)
    (clippedInt : IntervalIntegrable (fun t => defect (min hi (max lo 0)) (desired t) (floor t)) volume a b) :
    (∫ t in a..b, defect gap (desired t) (floor t)) ≤
      (∫ t in a..b, defect (min hi (max lo 0)) (desired t) (floor t)) :=
  intervalIntegral.integral_mono_on timeOrder gapInt clippedInt (fun _ _ => nearest_zero loGap hiGap)

end GeoLean.Numerics.LimitedFluxDefect
