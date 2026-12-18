import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Positive conservative finite compartment iterates and Poisson tail mass.
A series representation or time derivative for a particular continuous
model needs its additional summability, differentiation, and initial-value
justifications. -/

namespace GeoLean.Numerics.ConservativeCompartmentSeries

open scoped BigOperators

variable {Cell : Type*} [Fintype Cell]

def transition (kernel : Cell → Cell → ℝ) (input : Cell → ℝ) (i : Cell) : ℝ :=
  ∑ j, kernel i j * input j

theorem transition_conserves (kernel : Cell → Cell → ℝ) (state : Cell → ℝ)
    (stochastic : ∀ j, ∑ i, kernel i j = 1) :
    ∑ i, transition kernel state i = ∑ j, state j := by
  simp only [transition]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, stochastic, one_mul]

theorem transition_nonnegative (kernel : Cell → Cell → ℝ) (state : Cell → ℝ)
    (kernelPositive : ∀ i j, 0 ≤ kernel i j) (statePositive : ∀ j, 0 ≤ state j) (i : Cell) :
    0 ≤ transition kernel state i := by
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (kernelPositive i j) (statePositive j))

def iterate (kernel : Cell → Cell → ℝ) (opening addition : Cell → ℝ) : ℕ → Cell → ℝ
  | 0 => opening
  | n + 1 => fun i => transition kernel (iterate kernel opening addition n) i + addition i

theorem iterate_inventory (kernel : Cell → Cell → ℝ) (opening addition : Cell → ℝ)
    (stochastic : ∀ j, ∑ i, kernel i j = 1) (n : ℕ) :
    ∑ i, iterate kernel opening addition n i =
      (∑ i, opening i) + (n : ℝ) * ∑ i, addition i := by
  induction n with
  | zero => simp [iterate]
  | succ n ih =>
    simp only [iterate, Finset.sum_add_distrib, transition_conserves _ _ stochastic, ih,
      Nat.cast_succ]
    ring

theorem iterate_nonnegative (kernel : Cell → Cell → ℝ) (opening addition : Cell → ℝ)
    (kernelPositive : ∀ i j, 0 ≤ kernel i j) (openingPositive : ∀ i, 0 ≤ opening i)
    (additionPositive : ∀ i, 0 ≤ addition i) (n : ℕ) :
    ∀ i, 0 ≤ iterate kernel opening addition n i := by
  induction n with
  | zero => exact openingPositive
  | succ n ih =>
    intro i
    exact add_nonneg (transition_nonnegative _ _ kernelPositive ih i) (additionPositive i)

theorem omitted_term_budget (k : ℕ) (initial sourcePerIteration mean weight nextWeight : ℝ)
    (poissonStep : (k + 1 : ℝ) * nextWeight = mean * weight) :
    nextWeight * (initial + (k + 1 : ℝ) * sourcePerIteration) =
      initial * nextWeight + sourcePerIteration * mean * weight := by
  calc
    _ = initial * nextWeight + sourcePerIteration * ((k + 1 : ℝ) * nextWeight) := by ring
    _ = _ := by rw [poissonStep]; ring

theorem finite_tail_budget (initial sourcePerIteration mean : ℝ)
    (weight : ℕ → ℝ) (omittedPredecessors : Finset ℕ)
    (poissonStep : ∀ k : ℕ, (k + 1 : ℝ) * weight (k + 1) = mean * weight k) :
    (∑ k ∈ omittedPredecessors, weight (k + 1) * (initial + (k + 1 : ℝ) * sourcePerIteration)) =
      initial * (∑ k ∈ omittedPredecessors, weight (k + 1)) +
        (sourcePerIteration * mean) * ∑ k ∈ omittedPredecessors, weight k := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  exact omitted_term_budget k initial sourcePerIteration mean (weight k) (weight (k + 1))
    (poissonStep k)

/-- The decrease of the squared complement across the unit interval is
bounded by twice the change in the normalized argument. -/
theorem squared_complement_decrease {a b : ℝ}
    (left : 0 ≤ a) (ordered : a ≤ b) (right : b ≤ 1) :
    0 ≤ (1-a)^2 - (1-b)^2 ∧ (1-a)^2 - (1-b)^2 ≤ 2 * (b-a) := by
  have factor : (1-a)^2 - (1-b)^2 = (b-a) * (2-a-b) := by ring
  have separation : 0 ≤ b-a := sub_nonneg.mpr ordered
  have lowerFactor : 0 ≤ 2-a-b := by linarith only [ordered, right]
  have upperFactor : 2-a-b ≤ 2 := by linarith only [left, ordered]
  rw [factor]
  exact ⟨mul_nonneg separation lowerFactor,
    (mul_le_mul_of_nonneg_left upperFactor separation).trans_eq (mul_comm (b-a) 2)⟩

/-- A monotone update preserves the order when the lower path is projected
downward after each update. -/
theorem downward_projection_preserves_order
    (step : ℕ → (Cell → ℝ) → Cell → ℝ) (exactState projected : ℕ → Cell → ℝ)
    (orderedStep : ∀ k, Monotone (step k))
    (upperStep : ∀ k, exactState (k+1) = step k (exactState k))
    (lowerStep : ∀ k, projected (k+1) ≤ step k (projected k))
    (opening : projected 0 ≤ exactState 0) (n : ℕ) :
    projected n ≤ exactState n := by
  induction n with
  | zero => exact opening
  | succ n ih =>
    rw [upperStep n]
    exact (lowerStep n).trans (orderedStep n ih)

/-- For two ordered paths with identical supplies, the output gap is
bounded by the initial inventory gap plus actual discarded inventory.
The balance is at the exact update, prior to the lower path's projection. -/
theorem output_gap_le_projected_mass
    (massGap outputGap otherLossGap discarded : ℕ → ℝ)
    (balance : ∀ k, massGap (k+1) + outputGap k + otherLossGap k = massGap k + discarded k)
    (inventory : ∀ k, 0 ≤ massGap k) (output : ∀ k, 0 ≤ outputGap k)
    (loss : ∀ k, 0 ≤ otherLossGap k) (n : ℕ) :
    0 ≤ (∑ k ∈ Finset.range n, outputGap k) ∧
      (∑ k ∈ Finset.range n, outputGap k) ≤ massGap 0 + ∑ k ∈ Finset.range n, discarded k := by
  have telescoped : ∀ j, massGap j + (∑ k ∈ Finset.range j, outputGap k) +
      (∑ k ∈ Finset.range j, otherLossGap k) = massGap 0 + ∑ k ∈ Finset.range j, discarded k := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [Finset.sum_range_succ]
      linarith only [ih, balance j]
  refine ⟨Finset.sum_nonneg (fun k _ => output k), ?_⟩
  have lost : 0 ≤ ∑ k ∈ Finset.range n, otherLossGap k := Finset.sum_nonneg (fun k _ => loss k)
  linarith only [telescoped n, inventory n, lost]

/-- The same balance bounds retained inventory when external losses
are ordered and projection only discards mass. -/
theorem inventory_gap_le_projected_mass
    (massGap outputGap otherLossGap discarded : ℕ → ℝ)
    (balance : ∀ k, massGap (k+1) + outputGap k + otherLossGap k = massGap k + discarded k)
    (output : ∀ k, 0 ≤ outputGap k) (loss : ∀ k, 0 ≤ otherLossGap k) (n : ℕ) :
    massGap n ≤ massGap 0 + ∑ k ∈ Finset.range n, discarded k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    linarith only [ih, balance n, output n, loss n]

/-- A discard budget contributes to the upper error only. A separate
two-sided error covers the continuum relative to the unprojected step. -/
theorem stock_outer_with_downward_projection
    (rounded unprojected trueStock continuumError projectionError physicalCap : ℝ)
    (ordered : rounded ≤ unprojected) (discard : unprojected - rounded ≤ projectionError)
    (continuum : |trueStock - unprojected| ≤ continuumError)
    (nonnegative : 0 ≤ trueStock) (physicalUpper : trueStock ≤ physicalCap) :
    max 0 (rounded - continuumError) ≤ trueStock ∧
      trueStock ≤ min physicalCap (rounded + continuumError + projectionError) := by
  obtain ⟨lo, hi⟩ := abs_le.mp continuum
  exact ⟨max_le nonnegative (by linarith only [ordered, lo]),
    le_min physicalUpper (by linarith only [discard, hi])⟩

/-- Enclose a signed change using endpoints from the same realized path. -/
theorem signed_stock_change
    (opening closing openingLower openingUpper closingLower closingUpper : ℝ)
    (openingLo : openingLower ≤ opening) (openingHi : opening ≤ openingUpper)
    (closingLo : closingLower ≤ closing) (closingHi : closing ≤ closingUpper) :
    closingLower - openingUpper ≤ closing - opening ∧
      closing - opening ≤ closingUpper - openingLower :=
  ⟨sub_le_sub closingLo openingHi, sub_le_sub closingHi openingLo⟩

#print axioms inventory_gap_le_projected_mass
#print axioms stock_outer_with_downward_projection
#print axioms signed_stock_change
#print axioms iterate_inventory
#print axioms iterate_nonnegative
#print axioms finite_tail_budget
#print axioms squared_complement_decrease
#print axioms output_gap_le_projected_mass

end GeoLean.Numerics.ConservativeCompartmentSeries
