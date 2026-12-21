import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum

/-! Interval decisions at a fixed cutoff and identification bounds
when some units of a fixed cohort have unresolved outcomes. -/

namespace GeoLean.Statistics.ThresholdBounds

inductive Verdict where
  | clears
  | fails
  | inconclusive
  deriving DecidableEq

/-- For a required minimum, equality meets the adopted cutoff. -/
def minimumVerdict (cutoff lower upper : ℚ) : Verdict :=
  if cutoff ≤ lower then .clears
  else if upper < cutoff then .fails
  else .inconclusive

theorem minimumVerdict_sound {cutoff lower upper value : ℚ}
    (inside : lower ≤ value ∧ value ≤ upper) :
    (minimumVerdict cutoff lower upper = .clears → cutoff ≤ value) ∧
    (minimumVerdict cutoff lower upper = .fails → value < cutoff) := by
  by_cases clears : cutoff ≤ lower
  · simp [minimumVerdict, clears, clears.trans inside.1]
  · by_cases fails : upper < cutoff
    · simp [minimumVerdict, clears, fails, inside.2.trans_lt fails]
    · simp [minimumVerdict, clears, fails]

theorem minimumVerdict_straddles {cutoff lower upper : ℚ}
    (below : lower < cutoff) (above : cutoff ≤ upper) :
    minimumVerdict cutoff lower upper = .inconclusive := by
  simp [minimumVerdict, not_le_of_gt below, not_lt_of_ge above]

/-- With the original eligible denominator, unknown outcomes contribute
between zero and the number unresolved. The endpoints are attained by
assigning all unresolved outcomes in the same direction. This is an
identification bound before any sampling-confidence calculation. -/
theorem failure_rate_with_unresolved {eligible confirmed unknown adverseAmongUnknown : ℕ}
    (nonempty : 0 < eligible) (unknownBound : adverseAmongUnknown ≤ unknown) :
    (confirmed : ℚ) / eligible ≤ ((confirmed + adverseAmongUnknown : ℕ) : ℚ) / eligible ∧
      ((confirmed + adverseAmongUnknown : ℕ) : ℚ) / eligible ≤ ((confirmed + unknown : ℕ) : ℚ) / eligible := by
  have h : (0 : ℚ) ≤ (eligible : ℚ) :=
    (show (0 : ℚ) < (eligible : ℚ) by exact_mod_cast nonempty).le
  constructor
  · apply div_le_div_of_nonneg_right _ h
    exact_mod_cast (Nat.le_add_right confirmed adverseAmongUnknown)
  · apply div_le_div_of_nonneg_right _ h
    exact_mod_cast (Nat.add_le_add_left unknownBound confirmed)

end GeoLean.Statistics.ThresholdBounds
