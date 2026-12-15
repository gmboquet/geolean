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
    (poissonStep : ∀ k, (k + 1 : ℝ) * weight (k + 1) = mean * weight k) :
    (∑ k ∈ omittedPredecessors, weight (k + 1) * (initial + (k + 1 : ℝ) * sourcePerIteration)) =
      initial * (∑ k ∈ omittedPredecessors, weight (k + 1)) +
        (sourcePerIteration * mean) * ∑ k ∈ omittedPredecessors, weight k := by
  simp_rw [omitted_term_budget _ _ _ _ _ _ (poissonStep _), Finset.sum_add_distrib, Finset.mul_sum]

#print axioms iterate_inventory
#print axioms iterate_nonnegative
#print axioms finite_tail_budget

end GeoLean.Numerics.ConservativeCompartmentSeries
