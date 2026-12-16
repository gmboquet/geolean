import Mathlib

/-! # Local exact-cover constraints for two sequential decisions

One Boolean token records an action in a global information class.
A local action at the same occurrence must cover the complementary
token. In a two-decision policy, acting at the first opportunity
suppresses the second opportunity.
-/

namespace GeoLean.Validation.SequentialDecisionCover

/-- The opposed class token and the local token partition the two possible
values exactly when the chosen actions agree. -/
theorem complementary_tokens_iff_agree (classAction localAction : Bool) :
    (Disjoint ({!classAction} : Finset Bool) {localAction} ∧
      ({!classAction} : Finset Bool) ∪ {localAction} = Finset.univ) ↔
    classAction = localAction := by
  cases classAction <;> cases localAction <;> decide

/-- A late action is effective only after the early decision stays quiet. -/
def effective (early late : Bool) : Bool × Bool := (early, !early && late)

theorem early_suppresses_late (late : Bool) :
    effective true late = (true, false) := by
  cases late <;> rfl

theorem quiet_early_preserves_late (late : Bool) :
    effective false late = (false, late) := by
  cases late <;> rfl

end GeoLean.Validation.SequentialDecisionCover
