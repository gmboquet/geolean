import GeoLean.Numerics.ConservativeInputSupport

/-!
# Positive shifts of conservative compartment generators

An admissible forward step of a Metzler generator with zero column sums
is a nonnegative conservative transition. Its signed one-norm contracts.
Every finite nonnegative weighted sum of its homogeneous iterates inherits
the appropriate retained-weight bound. A continuous model still needs a
separate equality or limiting argument connecting its propagator to the
weighted series.
-/

namespace GeoLean.Numerics.ConservativeGeneratorShift

open scoped BigOperators
open ConservativeCompartmentSeries ConservativeInputSupport

variable {Cell : Type*} [Fintype Cell] [DecidableEq Cell]

def shiftedTransition (matrix : Cell → Cell → ℝ) (step : ℝ) (i j : Cell) : ℝ :=
  (if i = j then 1 else 0) + step * matrix i j

theorem shiftedTransition_nonnegative (matrix : Cell → Cell → ℝ) (step : ℝ)
    (stepPositive : 0 ≤ step) (offDiagonal : ∀ i j, i ≠ j → 0 ≤ matrix i j)
    (diagonal : ∀ j, 0 ≤ 1 + step * matrix j j) (i j : Cell) :
    0 ≤ shiftedTransition matrix step i j := by
  by_cases same : i = j
  · subst i
    simpa only [shiftedTransition, if_true, eq_self] using diagonal j
  · simpa only [shiftedTransition, if_neg same, zero_add] using
      mul_nonneg stepPositive (offDiagonal i j same)

theorem shiftedTransition_column_sum (matrix : Cell → Cell → ℝ) (step : ℝ)
    (conserved : ∀ j, (∑ i, matrix i j) = 0) (j : Cell) :
    (∑ i, shiftedTransition matrix step i j) = 1 := by
  simp only [shiftedTransition, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, conserved j, mul_zero, add_zero]

theorem homogeneous_iterate_l1 (kernel : Cell → Cell → ℝ) (opening : Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (conserved : ∀ j, (∑ i, kernel i j) = 1) (n : ℕ) :
    (∑ i, |iterate kernel opening (fun _ => 0) n i|) ≤ ∑ i, |opening i| := by
  induction n with
  | zero => simp [iterate]
  | succ n earlier =>
      simp only [iterate, add_zero]
      exact (transition_l1_contraction kernel _ positive conserved).trans earlier

theorem retained_series_l1 (kernel : Cell → Cell → ℝ) (opening : Cell → ℝ)
    (terms : Finset ℕ) (weight : ℕ → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (conserved : ∀ j, (∑ i, kernel i j) = 1)
    (nonnegative : ∀ n ∈ terms, 0 ≤ weight n) :
    (∑ i, |∑ n ∈ terms, weight n * iterate kernel opening (fun _ => 0) n i|) ≤
      (∑ n ∈ terms, weight n) * ∑ i, |opening i| := by
  calc
    _ ≤ ∑ i, ∑ n ∈ terms, weight n * |iterate kernel opening (fun _ => 0) n i| := by
      apply Finset.sum_le_sum
      intro i _
      apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
      apply Finset.sum_congr rfl
      intro n member
      rw [abs_mul, abs_of_nonneg (nonnegative n member)]
    _ = ∑ n ∈ terms, weight n * ∑ i, |iterate kernel opening (fun _ => 0) n i| := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ n ∈ terms, weight n * ∑ i, |opening i| :=
      Finset.sum_le_sum (fun n member => mul_le_mul_of_nonneg_left
        (homogeneous_iterate_l1 kernel opening positive conserved n) (nonnegative n member))
    _ = _ := by rw [Finset.sum_mul]

#print axioms shiftedTransition_nonnegative
#print axioms shiftedTransition_column_sum
#print axioms homogeneous_iterate_l1
#print axioms retained_series_l1

end GeoLean.Numerics.ConservativeGeneratorShift
