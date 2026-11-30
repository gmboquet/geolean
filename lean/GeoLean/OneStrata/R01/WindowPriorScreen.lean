import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A full-domain window can leave all unary likelihoods unchanged while
changing an endpoint replacement that averages selected window centers. -/
namespace GeoLean.OneStrata.R01.WindowPriorScreen

def center (younger older : ℚ) : ℚ := (younger + older) / 2
def average (centers : List ℚ) : ℚ := centers.sum / (centers.length : ℚ)

theorem include_center_shift (centers : List ℚ) (extra : ℚ) (nonempty : centers ≠ []) :
    average (extra :: centers) - average centers =
      (extra - average centers) / ((centers.length : ℚ) + 1) := by
  have positive : (0 : ℚ) < centers.length := by
    exact_mod_cast List.length_pos_iff.mpr nonempty
  have nextPositive : 0 < (centers.length : ℚ) + 1 := add_pos positive (by norm_num)
  simp only [average, List.sum_cons, List.length_cons, Nat.cast_succ]
  field_simp [positive.ne', nextPositive.ne']
  ring

theorem include_center_eq_iff (centers : List ℚ) (extra : ℚ) (nonempty : centers ≠ []) :
    average (extra :: centers) = average centers ↔ extra = average centers := by
  rw [← sub_eq_zero, include_center_shift centers extra nonempty]
  have denominator : (centers.length : ℚ) + 1 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Nat.cast_nonneg centers.length) zero_lt_one).ne'
  rw [div_eq_zero_iff, or_iff_left denominator, sub_eq_zero]

#print axioms include_center_shift
#print axioms include_center_eq_iff

end GeoLean.OneStrata.R01.WindowPriorScreen
