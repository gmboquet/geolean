import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact optimality for one OneStrata R03 grouped weighted projection.
Each distinct depth has its effective original weight, weighted target sum,
and intersection of registered age bounds. Those original group projections
and their correspondence to the archive are supplied by the caller. -/
namespace GeoLean.OneStrata.R03.PriorProjection

structure Group where
  depth : ℚ
  weight : ℚ
  weightedTarget : ℚ
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

structure Row where
  group : Group
  fitted : ℚ
  gradientHalf : ℚ
  outgoing : ℚ
  lowerMultiplier : ℚ
  upperMultiplier : ℚ
  deriving DecidableEq, Repr

def Row.Local (row : Row) (incoming : ℚ) : Prop :=
  (0 < row.group.weight ∧ row.group.lower ≤ row.fitted ∧ row.fitted ≤ row.group.upper) ∧
  (0 ≤ row.outgoing ∧ 0 ≤ row.lowerMultiplier ∧ 0 ≤ row.upperMultiplier) ∧
  ((row.lowerMultiplier = 0 ∨ row.fitted = row.group.lower) ∧
    (row.upperMultiplier = 0 ∨ row.fitted = row.group.upper)) ∧
  row.gradientHalf = row.group.weight * row.fitted - row.group.weightedTarget ∧
  row.gradientHalf + row.outgoing - incoming - row.lowerMultiplier + row.upperMultiplier = 0

set_option synthInstance.maxSize 256 in
instance (row : Row) (incoming : ℚ) : Decidable (row.Local incoming) := by
  unfold Row.Local
  infer_instance

def Row.Follows (row : Row) (next : Option Row) : Prop :=
  match next with
  | none => row.outgoing = 0
  | some successor => row.group.depth < successor.group.depth ∧ row.fitted ≤ successor.fitted ∧
      (row.outgoing = 0 ∨ row.fitted = successor.fitted)

instance (row : Row) (next : Option Row) : Decidable (row.Follows next) := by
  cases next <;> unfold Row.Follows <;> infer_instance

def Certified : ℚ → List Row → Prop
  | _, [] => True
  | incoming, row :: tail =>
    row.Local incoming ∧ row.Follows tail.head? ∧ Certified row.outgoing tail

instance (incoming : ℚ) (rows : List Row) : Decidable (Certified incoming rows) := by
  induction rows generalizing incoming with
  | nil => change Decidable True; infer_instance
  | cons row tail ih =>
    change Decidable (row.Local incoming ∧ row.Follows tail.head? ∧ Certified row.outgoing tail)
    letI := ih row.outgoing
    infer_instance

/-- Zero incoming and outgoing boundary multipliers and the exact selected
ordered groups are part of the check. -/
def accepts (original : List Group) (rows : List Row) : Bool :=
  !rows.isEmpty && decide (rows.map Row.group = original) && decide (Certified 0 rows)

def Feasible : List Row → List ℚ → Prop
  | [], [] => True
  | row :: tail, age :: ages =>
    row.group.lower ≤ age ∧ age ≤ row.group.upper ∧
      (match ages with
        | [] => True
        | next :: _ => age ≤ next) ∧ Feasible tail ages
  | _, _ => False

/-- The additive constant in the weighted squared loss cancels from
each difference. -/
def Group.quadratic (group : Group) (age : ℚ) : ℚ :=
  group.weight * age ^ 2 - 2 * group.weightedTarget * age

def costChange : List Row → List ℚ → ℚ
  | row :: tail, age :: ages =>
    row.group.quadratic age - row.group.quadratic row.fitted + costChange tail ages
  | _, _ => 0

def squaredChange : List Row → List ℚ → ℚ
  | row :: tail, age :: ages => row.group.weight * (age - row.fitted) ^ 2 + squaredChange tail ages
  | _, _ => 0

private def displacement : List Row → List ℚ → ℚ
  | row :: _, age :: _ => age - row.fitted
  | _, _ => 0

private theorem localStationarity {row : Row} {incoming age : ℚ}
    (checked : row.Local incoming) (lower : row.group.lower ≤ age) (upper : age ≤ row.group.upper) :
    incoming * (age - row.fitted) - row.outgoing * (age - row.fitted) ≤
      row.gradientHalf * (age - row.fitted) := by
  obtain ⟨_, ⟨_, lowerNonnegative, upperNonnegative⟩, ⟨lowerSlack, upperSlack⟩, _, stationarity⟩ :=
    checked
  have lowerTerm : 0 ≤ row.lowerMultiplier * (age - row.fitted) := by
    rcases lowerSlack with zero | active
    · simp [zero]
    · rw [active]
      exact mul_nonneg lowerNonnegative (sub_nonneg.mpr lower)
  have upperTerm : row.upperMultiplier * (age - row.fitted) ≤ 0 := by
    rcases upperSlack with zero | active
    · simp [zero]
    · rw [active]
      exact mul_nonpos_of_nonneg_of_nonpos upperNonnegative (sub_nonpos.mpr upper)
  have expanded := congrArg (fun gradient : ℚ => gradient * (age - row.fitted)) stationarity
  nlinarith [lowerTerm, upperTerm, expanded]

private theorem edgeTransport (row : Row) (tail : List Row) (age : ℚ) (ages : List ℚ)
    (checked : row.Follows tail.head?) (nonnegative : 0 ≤ row.outgoing)
    (feasible : Feasible (row :: tail) (age :: ages)) :
    row.outgoing * (age - row.fitted) ≤ row.outgoing * displacement tail ages := by
  cases tail with
  | nil =>
    change row.outgoing = 0 at checked
    simp [checked]
  | cons next later =>
    cases ages with
    | nil => simp [Feasible] at feasible
    | cons successor rest =>
      obtain ⟨_, _, monotone, _⟩ := feasible
      change row.group.depth < next.group.depth ∧ row.fitted ≤ next.fitted ∧
        (row.outgoing = 0 ∨ row.fitted = next.fitted) at checked
      rcases checked.2.2 with zero | active
      · simp [zero]
      · change row.outgoing * (age - row.fitted) ≤ row.outgoing * (successor - next.fitted)
        rw [active]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right monotone _) nonnegative

private theorem telescoping {incoming : ℚ} {rows : List Row} {ages : List ℚ}
    (checked : Certified incoming rows) (feasible : Feasible rows ages) :
    squaredChange rows ages + 2 * incoming * displacement rows ages ≤ costChange rows ages := by
  induction rows generalizing incoming ages with
  | nil => simp [squaredChange, displacement, costChange]
  | cons row tail ih =>
    cases ages with
    | nil => simp [Feasible] at feasible
    | cons age rest =>
      obtain ⟨stationary, adjacent, continuation⟩ := checked
      have edgeBound := edgeTransport row tail age rest adjacent stationary.2.1.1 feasible
      obtain ⟨lower, upper, _, restFeasible⟩ := feasible
      have restBound := ih continuation restFeasible
      have localBound := localStationarity stationary lower upper
      have expansion :
          row.group.quadratic age - row.group.quadratic row.fitted =
            row.group.weight * (age - row.fitted) ^ 2 + 2 * row.gradientHalf * (age - row.fitted) := by
        rw [stationary.2.2.2.1]
        unfold Group.quadratic
        ring
      simp only [squaredChange, displacement, costChange, expansion]
      linarith

theorem fittedFeasible {incoming : ℚ} {rows : List Row} (checked : Certified incoming rows) :
    Feasible rows (rows.map Row.fitted) := by
  induction rows generalizing incoming with
  | nil => trivial
  | cons row tail ih =>
    obtain ⟨bounds, next, rest⟩ := checked
    refine ⟨bounds.1.2.1, bounds.1.2.2, ?_, ih rest⟩
    cases tail with
    | nil => trivial
    | cons successor later => exact next.2.1

theorem squaredChange_nonnegative {incoming : ℚ} {rows : List Row} (checked : Certified incoming rows)
    (ages : List ℚ) : 0 ≤ squaredChange rows ages := by
  induction rows generalizing incoming ages with
  | nil => simp [squaredChange]
  | cons row tail ih =>
    cases ages with
    | nil => simp [squaredChange]
    | cons age rest =>
      exact add_nonneg (mul_nonneg checked.1.1.1.le (sq_nonneg _)) (ih checked.2.2 rest)

/-- A selected checked certificate proves every feasible alternative has at
least its exact weighted square change in extra objective value. -/
theorem checkedOptimal {original : List Group} {rows : List Row}
    (accepted : accepts original rows = true) :
    rows.map Row.group = original ∧ Feasible rows (rows.map Row.fitted) ∧
      ∀ ages, Feasible rows ages → 0 ≤ squaredChange rows ages ∧ squaredChange rows ages ≤ costChange rows ages := by
  simp only [accepts, Bool.and_eq_true, decide_eq_true_eq] at accepted
  refine ⟨accepted.1.2, fittedFeasible accepted.2, ?_⟩
  intro ages feasible
  exact ⟨squaredChange_nonnegative accepted.2 ages, by simpa using telescoping accepted.2 feasible⟩

end GeoLean.OneStrata.R03.PriorProjection
