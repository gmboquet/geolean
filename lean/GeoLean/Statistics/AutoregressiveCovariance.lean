import Mathlib.Data.Nat.Dist
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite stationary AR(1) covariance matrices

An explicit lower triangular innovation loading factors the unit-variance
covariance matrix. Its diagonal innovation variances are (1) at the
initial site and (1-ρ^2) at succeeding sites.
-/

namespace GeoLean.Statistics.AutoregressiveCovariance

open Matrix
open scoped BigOperators

noncomputable section

def kernel (ρ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => ρ ^ (i.val.dist j.val)

def loading (ρ : ℝ) (i k : ℕ) : ℝ :=
  if k ≤ i then ρ ^ (i - k) else 0

def innovationVariance (ρ : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 1 else 1 - ρ ^ 2

def loadingMatrix (ρ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i k => loading ρ i.val k.val

private theorem loading_succ (ρ : ℝ) (i k : ℕ) (hk : k ≤ i) :
    loading ρ (i + 1) k = ρ * loading ρ i k := by
  rw [loading, if_pos (by omega : k ≤ i + 1), loading, if_pos hk,
    show i + 1 - k = (i - k) + 1 by omega, pow_succ, mul_comm]

private theorem diagonal_gram (ρ : ℝ) (i : ℕ) :
    (∑ k ∈ Finset.range (i + 1), loading ρ i k * innovationVariance ρ k * loading ρ i k) = 1 := by
  induction i with
  | zero => simp [loading, innovationVariance]
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have hsum : (∑ k ∈ Finset.range (i + 1),
        loading ρ (i + 1) k * innovationVariance ρ k * loading ρ (i + 1) k) =
        ρ ^ 2 * ∑ k ∈ Finset.range (i + 1),
          loading ρ i k * innovationVariance ρ k * loading ρ i k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      simp_rw [loading_succ ρ i k (by have := Finset.mem_range.mp hk; omega)]
      ring
    rw [hsum, ih]
    simp [loading, innovationVariance]

private theorem gram_entry_of_le (ρ : ℝ) (n i j : ℕ) (h : i ≤ j) (hj : j < n) :
    (∑ k ∈ Finset.range n, loading ρ i k * innovationVariance ρ k * loading ρ j k) =
      ρ ^ (j - i) := by
  calc
    _ = ∑ k ∈ Finset.range (i + 1), loading ρ i k * innovationVariance ρ k * loading ρ j k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      have hki : ¬ k ≤ i := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
      simp [loading, hki]
    _ = ρ ^ (j - i) * ∑ k ∈ Finset.range (i + 1),
        loading ρ i k * innovationVariance ρ k * loading ρ i k := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hki := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkj := hki.trans h
      have he : j - k = (j - i) + (i - k) := by omega
      simp only [loading, if_pos hki, if_pos hkj, he, pow_add]
      ring
    _ = _ := by rw [diagonal_gram, mul_one]

theorem factorization (ρ : ℝ) (n : ℕ) :
    loadingMatrix ρ n * diagonal (fun k => innovationVariance ρ k.val) *
      (loadingMatrix ρ n)ᵀ = kernel ρ n := by
  ext i j
  rw [mul_apply]
  simp only [mul_diagonal, transpose_apply, loadingMatrix, Matrix.of_apply, kernel]
  rw [Fin.sum_univ_eq_sum_range (fun k => loading ρ i.val k *
    innovationVariance ρ k * loading ρ j.val k)]
  rcases le_total i.val j.val with h | h
  · rw [Nat.dist_eq_sub_of_le h]
    exact gram_entry_of_le ρ n i.val j.val h j.isLt
  · rw [Nat.dist_eq_sub_of_le_right h, ← gram_entry_of_le ρ n j.val i.val h i.isLt]
    exact Finset.sum_congr rfl fun k _ => by ring

theorem loading_det (ρ : ℝ) (n : ℕ) : (loadingMatrix ρ n).det = 1 := by
  have h : (loadingMatrix ρ n).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : i.val < j.val := hij
    change (if j.val ≤ i.val then ρ ^ (i.val - j.val) else 0) = 0
    exact if_neg (Nat.not_le_of_lt hij')
  rw [Matrix.det_of_lowerTriangular _ h]
  simp [loadingMatrix, loading]

theorem positive_definite (ρ : ℝ) (hρ : ρ^2 < 1) (n : ℕ) : (kernel ρ n).PosDef := by
  have hD : (diagonal (fun k : Fin n => innovationVariance ρ k.val)).PosDef := by
    rw [posDef_diagonal_iff]
    intro k
    unfold innovationVariance
    split
    · exact zero_lt_one
    · exact sub_pos.mpr hρ
  have hB : IsUnit (loadingMatrix ρ n) :=
    (isUnit_iff_isUnit_det _).2 (by rw [loading_det]; exact isUnit_one)
  rw [← factorization]
  simpa using hD.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hB)

end

end GeoLean.Statistics.AutoregressiveCovariance
