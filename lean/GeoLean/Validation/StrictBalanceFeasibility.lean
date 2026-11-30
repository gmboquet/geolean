import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! A finite clockless system can contain strict and closed constraints.
The common positive slack is logical and carries no time or material unit. -/
namespace GeoLean.Validation.StrictBalanceFeasibility

structure Row (State : Type*) where
  evaluate : State → ℝ
  bound : ℝ
  strict : Bool

def Row.Holds (row : Row State) (state : State) : Prop :=
  if row.strict then row.evaluate state < row.bound else row.evaluate state ≤ row.bound

def Row.WithSlack (row : Row State) (state : State) (slack : ℝ) : Prop :=
  row.evaluate state + (if row.strict then slack else 0) ≤ row.bound

def Holds (rows : List (Row State)) (state : State) : Prop :=
  ∀ row ∈ rows, row.Holds state

def ClosedRelaxation (rows : List (Row State)) (state : State) (slack : ℝ) : Prop :=
  0 ≤ slack ∧ slack ≤ 1 ∧ ∀ row ∈ rows, row.WithSlack state slack

private theorem Row.slack_mono (row : Row State) (state : State) {lower upper : ℝ} (ordered : lower ≤ upper)
    (bound : row.WithSlack state upper) : row.WithSlack state lower := by
  cases tag : row.strict
  · simpa only [Row.WithSlack, tag, Bool.false_eq_true, if_false] using bound
  · simp only [Row.WithSlack, tag, if_true] at bound ⊢
    exact (add_le_add_left ordered _).trans bound

private theorem positive_slack_of_holds (rows : List (Row State)) (state : State) (fits : Holds rows state) :
    ∃ slack : ℝ, 0 < slack ∧ ClosedRelaxation rows state slack := by
  induction rows with
  | nil => exact ⟨1, zero_lt_one, zero_le_one, le_rfl, by simp⟩
  | cons head rest ih =>
    obtain ⟨slack, positive, _, cap, tailFits⟩ := ih (fun row member => fits row (List.mem_cons_of_mem _ member))
    have first := fits head List.mem_cons_self
    cases tag : head.strict
    · refine ⟨slack, positive, positive.le, cap, ?_⟩
      intro row member
      rcases List.mem_cons.mp member with rfl | later
      · simpa [Row.WithSlack, Row.Holds, tag] using first
      · exact tailFits row later
    · have gap : 0 < head.bound - head.evaluate state := sub_pos.mpr (by simpa [Row.Holds, tag] using first)
      let smaller := min slack (head.bound - head.evaluate state)
      have smallerPos : 0 < smaller := lt_min positive gap
      have smallerLe : smaller ≤ slack := min_le_left _ _
      refine ⟨smaller, smallerPos, smallerPos.le, smallerLe.trans cap, ?_⟩
      intro row member
      rcases List.mem_cons.mp member with rfl | later
      · have room : smaller ≤ row.bound - row.evaluate state := min_le_right _ _
        simp only [Row.WithSlack, tag, if_true]
        linarith only [room]
      · exact row.slack_mono state smallerLe (tailFits row later)

theorem holds_iff_positive_slack (rows : List (Row State)) (state : State) :
    Holds rows state ↔ ∃ slack : ℝ, 0 < slack ∧ ClosedRelaxation rows state slack := by
  refine ⟨positive_slack_of_holds rows state, ?_⟩
  rintro ⟨slack, positive, _, _, inequalities⟩ row member
  have bound := inequalities row member
  cases tag : row.strict
  · simpa [Row.Holds, Row.WithSlack, tag] using bound
  · simp only [Row.WithSlack, Row.Holds, tag, if_true] at bound ⊢
    linarith only [positive, bound]

/-- A certified upper bound of zero on the closed relaxation excludes all
solutions of the original strict system, including every closure point. -/
theorem infeasible_of_nonpositive_slack (rows : List (Row State))
    (upper : ∀ state slack, ClosedRelaxation rows state slack → slack ≤ 0) :
    ¬ ∃ state, Holds rows state := by
  rintro ⟨state, holds⟩
  obtain ⟨slack, positive, relax⟩ := (holds_iff_positive_slack rows state).mp holds
  exact (not_lt_of_ge (upper state slack relax)) positive

#print axioms holds_iff_positive_slack
#print axioms infeasible_of_nonpositive_slack

end GeoLean.Validation.StrictBalanceFeasibility
