import Mathlib.Algebra.Order.Field.Rat

/-! Applicability of the full-window likelihood comparison to the source branch
that admits sequence positions to the age-depth blocks. An authenticated trace
must supply the coverage and resolved finite bounds after window lookup. -/
namespace GeoLean.OneStrata.R01.WindowEligibility

structure Bounds where
  younger : ℚ
  older : ℚ

structure Position where
  index : Nat
  covered : Bool
  resolved : Option Bounds

/-- In this branch a covered position enters a block only when its resolved
window has finite, ordered endpoints. The projection uses `none` for an
unresolved or nonfinite window. -/
def Position.eligible (position : Position) : Bool :=
  position.covered && match position.resolved with
    | none => false
    | some bounds => decide (bounds.younger ≤ bounds.older)

def eligibility (positions : List Position) : List (Nat × Bool) :=
  positions.map fun row => (row.index, row.eligible)

def retained (positions : List Position) : List Nat :=
  (eligibility positions).filterMap fun (index, eligible) => if eligible then some index else none

/-- A likelihood-only comparison first requires the same ordered eligibility
projection. Heights, block construction settings and the other registered
prediction factors still require independent correspondence. -/
def sameEligibility (fullWindow omittedWindow : List Position) : Bool :=
  decide (eligibility fullWindow = eligibility omittedWindow)

theorem sameEligibility_retains_same_rows {fullWindow omittedWindow : List Position}
    (checked : sameEligibility fullWindow omittedWindow = true) :
    retained fullWindow = retained omittedWindow := by
  have equal : eligibility fullWindow = eligibility omittedWindow := of_decide_eq_true checked
  simp only [retained, equal]

theorem covering_window_and_unresolved_omission_differ {index : Nat} {bounds : Bounds}
    (ordered : bounds.younger ≤ bounds.older) :
    (Position.mk index true (some bounds)).eligible = true ∧
    (Position.mk index true none).eligible = false := by
  simp [Position.eligible, ordered]

#print axioms sameEligibility_retains_same_rows
#print axioms covering_window_and_unresolved_omission_differ

end GeoLean.OneStrata.R01.WindowEligibility
