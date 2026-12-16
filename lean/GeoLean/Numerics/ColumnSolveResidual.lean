import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A finite inventory norm bound for implicit transport on unequal cells.
The unknowns are amounts. The coefficients already include the time step
and the donor-volume conversion. -/
namespace GeoLean.Numerics.ColumnSolveResidual
open scoped BigOperators
variable {Cell : Type*} [Fintype Cell]

theorem inverse_bound (T : Cell → Cell → ℝ) (z r : Cell → ℝ)
    (positive : ∀ i j, 0 ≤ T i j)
    (balance : ∀ i, (1 + ∑ k, T k i) * z i = r i + ∑ j, T i j * z j) :
    (∑ i, |z i|) ≤ ∑ i, |r i| := by
  have row (i : Cell) :
      (1 + ∑ k, T k i) * |z i| ≤ |r i| + ∑ j, T i j * |z j| := by
    have hn : 0 ≤ (1 + ∑ k, T k i) :=
      add_nonneg zero_le_one (Finset.sum_nonneg fun k _ => positive k i)
    calc
      _ = |(1 + ∑ k, T k i) * z i| := by rw [abs_mul, abs_of_nonneg hn]
      _ = |r i + ∑ j, T i j * z j| := by rw [balance i]
      _ ≤ |r i| + |∑ j, T i j * z j| := abs_add_le _ _
      _ ≤ _ := add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl fun j _ => by rw [abs_mul, abs_of_nonneg (positive i j)]))
  have exchange : (∑ i, ∑ j, T i j * |z j|) = ∑ j, (∑ i, T i j) * |z j| := by
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_mul]
  have total := Finset.sum_le_sum (s := Finset.univ) fun i _ => row i
  simp only [add_mul, one_mul, Finset.sum_add_distrib, exchange] at total
  exact le_of_add_le_add_right total

theorem fixed_window (z : Cell → ℝ) (window : Finset Cell) :
    |∑ i ∈ window, z i| ≤ ∑ i, |z i| := by
  exact le_trans (Finset.abs_sum_le_sum_abs _ _)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ window) fun _ _ _ => abs_nonneg _)

theorem rounded_residual {solve finish : ℝ} :
    |solve + finish| ≤ |solve| + |finish| := abs_add_le _ _

end GeoLean.Numerics.ColumnSolveResidual
