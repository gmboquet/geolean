import Mathlib

/-!
# Equation-(4) first-five predictor selection arithmetic

Three resolutions and seven domains are indexed by `Fin 3` and `Fin 7`.
Selection orders are supplied as data; `none` denotes no supplied selection.
Only orders one through five contribute `6 - order`, exactly as in the source.
No selection order or fitted correlation is inferred here.
-/

namespace GeoLean.Climate.DGPI

/-- The three supplied grid resolutions in equation (4). -/
abbrev Resolution := Fin 3

/-- Global plus the six supplied basin domains in equation (4). -/
abbrev Domain := Fin 7

/-- A supplied selection order at every resolution and domain. -/
abbrev SelectionOrders := Resolution → Domain → Option ℕ

/-- One cell's signed integer contribution under the first-five rule. -/
def contribution : Option ℕ → ℤ
  | some order => if 1 ≤ order ∧ order ≤ 5 then (6 : ℤ) - (order : ℤ) else 0
  | none => 0

/-- `∑ i^3 ∑ j^7 (6 - x_ij)`, excluding cells outside the first five. -/
def selectionScore (orders : SelectionOrders) : ℤ :=
  ∑ i : Resolution, ∑ j : Domain, contribution (orders i j)

@[simp] theorem contribution_none : contribution none = 0 := rfl

theorem contribution_some_of_firstFive {order : ℕ}
    (hlower : 1 ≤ order) (hupper : order ≤ 5) :
    contribution (some order) = (6 : ℤ) - (order : ℤ) := by
  simp [contribution, hlower, hupper]

theorem contribution_some_of_five_lt {order : ℕ} (h : 5 < order) :
    contribution (some order) = 0 := by
  simp [contribution, not_le.mpr h]

theorem contribution_some_zero : contribution (some 0) = 0 := by
  simp [contribution]

theorem contribution_nonneg (order : Option ℕ) : 0 ≤ contribution order := by
  cases order with
  | none => simp
  | some n =>
      by_cases h : 1 ≤ n ∧ n ≤ 5
      · rw [contribution_some_of_firstFive h.1 h.2]
        omega
      · simp [contribution, h]

theorem contribution_le_five (order : Option ℕ) : contribution order ≤ 5 := by
  cases order with
  | none => simp
  | some n =>
      by_cases h : 1 ≤ n ∧ n ≤ 5
      · rw [contribution_some_of_firstFive h.1 h.2]
        omega
      · simp [contribution, h]

theorem selectionScore_nonneg (orders : SelectionOrders) : 0 ≤ selectionScore orders := by
  unfold selectionScore
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => contribution_nonneg _

/-- Twenty-one cells each contribute at most five, so the score is at most 105. -/
theorem selectionScore_le_105 (orders : SelectionOrders) : selectionScore orders ≤ 105 := by
  unfold selectionScore
  calc
    (∑ i : Resolution, ∑ j : Domain, contribution (orders i j)) ≤
        ∑ _i : Resolution, ∑ _j : Domain, (5 : ℤ) := by
      exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => contribution_le_five _
    _ = 105 := by simp

theorem selectionScore_congr {orders₁ orders₂ : SelectionOrders}
    (h : ∀ i j, orders₁ i j = orders₂ i j) : selectionScore orders₁ = selectionScore orders₂ := by
  unfold selectionScore
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h i j]

/-- Changing only post-fifth orders cannot change a zero contribution. -/
theorem contribution_after_five_irrelevant {m n : ℕ} (hm : 5 < m) (hn : 5 < n) :
    contribution (some m) = contribution (some n) := by
  rw [contribution_some_of_five_lt hm, contribution_some_of_five_lt hn]

/-- Fully expand the finite double sum when explicit cell arithmetic is needed. -/
theorem selectionScore_expand (orders : SelectionOrders) :
    selectionScore orders =
      ((((((contribution (orders 0 0) + contribution (orders 0 1) +
        contribution (orders 0 2) + contribution (orders 0 3) +
        contribution (orders 0 4) + contribution (orders 0 5) +
        contribution (orders 0 6)) +
        (contribution (orders 1 0) + contribution (orders 1 1) +
        contribution (orders 1 2) + contribution (orders 1 3) +
        contribution (orders 1 4) + contribution (orders 1 5) +
        contribution (orders 1 6))) +
        (contribution (orders 2 0) + contribution (orders 2 1) +
        contribution (orders 2 2) + contribution (orders 2 3) +
        contribution (orders 2 4) + contribution (orders 2 5) +
        contribution (orders 2 6)))))) := by
  simp [selectionScore, Fin.sum_univ_three, Fin.sum_univ_succ, add_assoc]

end GeoLean.Climate.DGPI
