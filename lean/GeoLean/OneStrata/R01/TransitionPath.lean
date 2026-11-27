import GeoLean.OneStrata.R01.MonotonePath
import Mathlib.Tactic.Ring

/-! A finite-grid path recurrence with explicit transition weights. This
extends the order-only kernel to declared duration or rate support. -/

namespace GeoLean.OneStrata.R01.TransitionPath

open MonotonePath
open scoped BigOperators

variable {bins : ℕ}

abbrev Kernel (bins : ℕ) := Fin bins → Fin bins → ℝ

structure Edge (bins : ℕ) where
  kernel : Kernel bins
  potential : Weights bins

noncomputable def forward (past : Weights bins) (edge : Edge bins) : Weights bins :=
  fun next => edge.potential next * ∑ older, past older * edge.kernel older next

noncomputable def backward (edge : Edge bins) (tail : Weights bins) : Weights bins :=
  fun older => ∑ next, edge.kernel older next * (edge.potential next * tail next)

theorem cut_move (past tail : Weights bins) (edge : Edge bins) :
    (∑ next, forward past edge next * tail next) =
      ∑ older, past older * backward edge tail older := by
  unfold forward backward
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro older _
  apply Finset.sum_congr rfl
  intro next _
  ring

noncomputable def suffixWeights : List (Edge bins) → Weights bins
  | [] => fun _ => 1
  | edge :: rest => backward edge (suffixWeights rest)

noncomputable def partition (past : Weights bins) (remaining : List (Edge bins)) : ℝ :=
  ∑ bin, (remaining.foldl forward past) bin

theorem partition_eq_cut (past : Weights bins) (remaining : List (Edge bins)) :
    partition past remaining = ∑ bin, past bin * suffixWeights remaining bin := by
  induction remaining generalizing past with
  | nil => simp [partition, suffixWeights]
  | cons edge remaining ih =>
    change partition (forward past edge) remaining = _
    rw [ih]
    exact cut_move past (suffixWeights remaining) edge

noncomputable def orderKernel : Kernel bins :=
  fun older younger => if younger ≤ older then 1 else 0

theorem forward_orderKernel (past potential : Weights bins) :
    forward past ⟨orderKernel, potential⟩ = forwardStep past potential := by
  funext next
  simp [forward, forwardStep, atLeast, orderKernel, Finset.sum_filter, mul_ite]

/-- The grid excludes rate-band violations completely. The age grid is
ordered with larger Ma older. Selecting rate bounds from observations and
establishing their admissibility remain separate obligations. -/
noncomputable def rateBandKernel (age : Fin bins → ℝ) (elapsedMin elapsedMax : ℝ) : Kernel bins :=
  fun older younger =>
    if younger ≤ older ∧ elapsedMin ≤ age older - age younger ∧
        age older - age younger ≤ elapsedMax then 1 else 0

theorem rateBandKernel_eq_zero_of_elapsed_outside (age : Fin bins → ℝ)
    (elapsedMin elapsedMax : ℝ) (older younger : Fin bins)
    (outside : age older - age younger < elapsedMin ∨ elapsedMax < age older - age younger) :
    rateBandKernel age elapsedMin elapsedMax older younger = 0 := by
  unfold rateBandKernel
  apply if_neg
  intro inside
  exact outside.elim (fun tooShort => (not_le_of_gt tooShort) inside.2.1)
    (fun tooLong => (not_le_of_gt tooLong) inside.2.2)

end GeoLean.OneStrata.R01.TransitionPath
