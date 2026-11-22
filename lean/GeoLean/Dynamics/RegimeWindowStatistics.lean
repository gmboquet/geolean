import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! Exact duration weighting across one independently selected regime change. -/
namespace GeoLean.Dynamics.RegimeWindowStatistics

open MeasureTheory

def weightedMean {Scalar : Type*} [Field Scalar]
    (leftDuration rightDuration left right : Scalar) : Scalar :=
  (leftDuration * left + rightDuration * right) / (leftDuration + rightDuration)

noncomputable def integralMean (response : ℝ → ℝ) (start finish : ℝ) : ℝ :=
  (∫ t in start..finish, response t) / (finish - start)

/-- The two local means compose even when the response jumps at the boundary. -/
theorem integralMean_adjacent {response : ℝ → ℝ} {start change finish : ℝ}
    (before : start < change) (after : change < finish)
    (before_integrable : IntervalIntegrable response volume start change)
    (after_integrable : IntervalIntegrable response volume change finish) :
    integralMean response start finish =
      weightedMean (change - start) (finish - change)
        (integralMean response start change) (integralMean response change finish) := by
  have left : change - start ≠ 0 := (sub_pos.mpr before).ne'
  have right : finish - change ≠ 0 := (sub_pos.mpr after).ne'
  have whole : finish - start ≠ 0 := (sub_pos.mpr (before.trans after)).ne'
  unfold integralMean weightedMean
  rw [← intervalIntegral.integral_add_adjacent_intervals before_integrable after_integrable,
    show change - start + (finish - change) = finish - start by ring]
  field_simp [left, right, whole]

theorem weightedMean_error {leftDuration rightDuration left right leftCenter rightCenter
    leftRadius rightRadius : ℝ}
    (left_positive : 0 < leftDuration) (right_positive : 0 < rightDuration)
    (left_error : |left - leftCenter| ≤ leftRadius) (right_error : |right - rightCenter| ≤ rightRadius) :
    |weightedMean leftDuration rightDuration left right -
      weightedMean leftDuration rightDuration leftCenter rightCenter| ≤
      weightedMean leftDuration rightDuration leftRadius rightRadius := by
  have decomposition :
      weightedMean leftDuration rightDuration left right -
        weightedMean leftDuration rightDuration leftCenter rightCenter =
      (leftDuration * (left - leftCenter) + rightDuration * (right - rightCenter)) /
          (leftDuration + rightDuration) := by
    unfold weightedMean
    rw [← sub_div]
    congr 1
    ring
  rw [decomposition, abs_div, abs_of_pos (add_pos left_positive right_positive)]
  apply div_le_div_of_nonneg_right _ (add_nonneg left_positive.le right_positive.le)
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul, abs_of_pos left_positive, abs_of_pos right_positive]
  exact add_le_add (mul_le_mul_of_nonneg_left left_error left_positive.le)
    (mul_le_mul_of_nonneg_left right_error right_positive.le)

theorem adjacent_window_enclosure {response : ℝ → ℝ} {start change finish beforeCenter afterCenter
    beforeRadius afterRadius : ℝ}
    (before : start < change) (after : change < finish)
    (before_integrable : IntervalIntegrable response volume start change)
    (after_integrable : IntervalIntegrable response volume change finish)
    (left : |integralMean response start change - beforeCenter| ≤ beforeRadius)
    (right : |integralMean response change finish - afterCenter| ≤ afterRadius) :
    |integralMean response start finish -
      weightedMean (change - start) (finish - change) beforeCenter afterCenter| ≤
      weightedMean (change - start) (finish - change) beforeRadius afterRadius := by
  rw [integralMean_adjacent before after before_integrable after_integrable]
  exact weightedMean_error (sub_pos.mpr before) (sub_pos.mpr after) left right

#print axioms integralMean_adjacent
#print axioms weightedMean_error
#print axioms adjacent_window_enclosure

end GeoLean.Dynamics.RegimeWindowStatistics
