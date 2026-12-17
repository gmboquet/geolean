import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Exact coordinate projections under one common total

The finite collection can contain signed components. Feasibility and every
coordinate projection are exact for a Cartesian product intersected with
one interval constraint on its sum. Different coordinate endpoints may
require different feasible vectors.
-/

namespace GeoLean.Numerics.ConservedBoxContraction

open scoped BigOperators

variable {ι : Type*} [DecidableEq ι]

/-- Retain the coordinate's original limits and remove values incompatible
with the largest or smallest total contribution of the other coordinates. -/
noncomputable def coordinateInterval (s : Finset ι) (lo hi : ι → ℝ)
    (totalLo totalHi : ℝ) (i : ι) : Set ℝ :=
  Set.Icc (max (lo i) (totalLo - ∑ j ∈ s.erase i, hi j))
    (min (hi i) (totalHi - ∑ j ∈ s.erase i, lo j))

/-- Every feasible vector survives the coordinate contraction. -/
theorem coordinate_contraction
    (s : Finset ι) (lo hi x : ι → ℝ) {totalLo totalHi : ℝ} {i : ι}
    (selected : i ∈ s) (inside : ∀ j ∈ s, lo j ≤ x j ∧ x j ≤ hi j)
    (total : totalLo ≤ (∑ j ∈ s, x j) ∧ (∑ j ∈ s, x j) ≤ totalHi) :
    x i ∈ coordinateInterval s lo hi totalLo totalHi i := by
  have restLo : (∑ j ∈ s.erase i, lo j) ≤ ∑ j ∈ s.erase i, x j :=
    Finset.sum_le_sum fun j hj => (inside j (Finset.mem_erase.mp hj).2).1
  have restHi : (∑ j ∈ s.erase i, x j) ≤ ∑ j ∈ s.erase i, hi j :=
    Finset.sum_le_sum fun j hj => (inside j (Finset.mem_erase.mp hj).2).2
  have joined := Finset.sum_erase_add s x selected
  change max (lo i) (totalLo - ∑ j ∈ s.erase i, hi j) ≤ x i ∧
    x i ≤ min (hi i) (totalHi - ∑ j ∈ s.erase i, lo j)
  exact ⟨max_le (inside i selected).1 (by linarith only [total.1, restHi, joined]),
    le_min (inside i selected).2 (by linarith only [total.2, restLo, joined])⟩

/-- Any total between the sums of the component endpoints is attainable.
Use one affine interpolation coefficient across the box. -/
theorem exists_box_sum
    (s : Finset ι) (lo hi : ι → ℝ) {total : ℝ}
    (ordered : ∀ j ∈ s, lo j ≤ hi j)
    (lower : (∑ j ∈ s, lo j) ≤ total) (upper : total ≤ ∑ j ∈ s, hi j) :
    ∃ x : ι → ℝ, (∀ j ∈ s, lo j ≤ x j ∧ x j ≤ hi j) ∧ (∑ j ∈ s, x j) = total := by
  by_cases zeroWidth : (∑ j ∈ s, lo j) = ∑ j ∈ s, hi j
  · exact ⟨lo, fun j hj => ⟨le_rfl, ordered j hj⟩, le_antisymm lower (upper.trans_eq zeroWidth.symm)⟩
  have width : 0 < (∑ j ∈ s, hi j) - ∑ j ∈ s, lo j :=
    sub_pos.mpr (lt_of_le_of_ne (lower.trans upper) zeroWidth)
  let t : ℝ := (total - ∑ j ∈ s, lo j) / ((∑ j ∈ s, hi j) - ∑ j ∈ s, lo j)
  have nonnegative : 0 ≤ t := div_nonneg (sub_nonneg.mpr lower) width.le
  have atMostOne : t ≤ 1 := (div_le_iff₀ width).2 (by linarith only [upper])
  have scaled : t * ((∑ j ∈ s, hi j) - ∑ j ∈ s, lo j) = total - ∑ j ∈ s, lo j := by
    dsimp only [t]
    exact div_mul_cancel₀ _ (ne_of_gt width)
  refine ⟨fun j => lo j + t * (hi j - lo j), ?_, ?_⟩
  · intro j hj
    have room : 0 ≤ hi j - lo j := sub_nonneg.mpr (ordered j hj)
    have fromLo := mul_nonneg nonnegative room
    have toHi := mul_le_mul_of_nonneg_right atMostOne room
    exact ⟨by linarith only [fromLo], by linarith only [toHi]⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, scaled]
    ring

/-- A box admits at least one vector satisfying a total band precisely when
that band and the box's attainable total interval overlap. -/
theorem feasible_iff
    (s : Finset ι) (lo hi : ι → ℝ) {totalLo totalHi : ℝ}
    (ordered : ∀ j ∈ s, lo j ≤ hi j) :
    (∃ x : ι → ℝ, (∀ j ∈ s, lo j ≤ x j ∧ x j ≤ hi j) ∧
      totalLo ≤ (∑ j ∈ s, x j) ∧ (∑ j ∈ s, x j) ≤ totalHi) ↔
    totalLo ≤ totalHi ∧ (∑ j ∈ s, lo j) ≤ totalHi ∧ totalLo ≤ ∑ j ∈ s, hi j := by
  constructor
  · rintro ⟨x, inside, lower, upper⟩
    refine ⟨lower.trans upper, ?_, ?_⟩
    · exact (Finset.sum_le_sum fun j hj => (inside j hj).1).trans upper
    · exact lower.trans (Finset.sum_le_sum fun j hj => (inside j hj).2)
  · rintro ⟨totalOrdered, loFits, hiFits⟩
    have totalsOrdered : (∑ j ∈ s, lo j) ≤ ∑ j ∈ s, hi j := Finset.sum_le_sum ordered
    let total := max (∑ j ∈ s, lo j) totalLo
    have totalFromLo : (∑ j ∈ s, lo j) ≤ total := le_max_left _ _
    have totalToHi : total ≤ ∑ j ∈ s, hi j := max_le totalsOrdered hiFits
    obtain ⟨x, inside, sum_eq⟩ := exists_box_sum s lo hi ordered totalFromLo totalToHi
    refine ⟨x, inside, ?_⟩
    rw [sum_eq]
    exact ⟨le_max_right _ _, max_le loFits totalOrdered⟩

/-- Each value in the contracted interval is attainable by a full vector.
The other coordinates carry whichever total is still required. -/
theorem coordinate_projection_iff
    (s : Finset ι) (lo hi : ι → ℝ) {totalLo totalHi : ℝ} {i : ι}
    (selected : i ∈ s) (ordered : ∀ j ∈ s, lo j ≤ hi j)
    (totalOrdered : totalLo ≤ totalHi) (value : ℝ) :
    (∃ x : ι → ℝ, x i = value ∧ (∀ j ∈ s, lo j ≤ x j ∧ x j ≤ hi j) ∧
      totalLo ≤ (∑ j ∈ s, x j) ∧ (∑ j ∈ s, x j) ≤ totalHi) ↔
    value ∈ coordinateInterval s lo hi totalLo totalHi i := by
  constructor
  · rintro ⟨x, own, inside, total⟩
    rw [← own]
    exact coordinate_contraction s lo hi x selected inside total
  · intro inside
    change max (lo i) (totalLo - ∑ j ∈ s.erase i, hi j) ≤ value ∧
      value ≤ min (hi i) (totalHi - ∑ j ∈ s.erase i, lo j) at inside
    have hLow := max_le_iff.mp inside.1
    have hHigh := le_min_iff.mp inside.2
    have orderedRest (j : ι) (hj : j ∈ s.erase i) : lo j ≤ hi j :=
      ordered j (Finset.mem_erase.mp hj).2
    let rest := max (∑ j ∈ s.erase i, lo j) (totalLo - value)
    have restFromLo : (∑ j ∈ s.erase i, lo j) ≤ rest := le_max_left _ _
    have restToHi : rest ≤ ∑ j ∈ s.erase i, hi j :=
      max_le (Finset.sum_le_sum orderedRest) (by linarith only [hLow.2])
    obtain ⟨y, boxed, sum_eq⟩ := exists_box_sum (s.erase i) lo hi orderedRest restFromLo restToHi
    let x : ι → ℝ := fun j => if j = i then value else y j
    have own : x i = value := by simp [x]
    have others (j : ι) (hj : j ∈ s.erase i) : x j = y j := by
      simp [x, (Finset.mem_erase.mp hj).1]
    have same : (∑ j ∈ s.erase i, x j) = ∑ j ∈ s.erase i, y j :=
      Finset.sum_congr rfl others
    have joined : (∑ j ∈ s, x j) = rest + value := by
      rw [← Finset.sum_erase_add s x selected, same, sum_eq, own]
    refine ⟨x, own, ?_, ?_⟩
    · intro j hj
      by_cases equal : j = i
      · subst j
        rw [own]
        exact ⟨hLow.1, hHigh.1⟩
      · have onRest : j ∈ s.erase i := Finset.mem_erase.mpr ⟨equal, hj⟩
        rw [others j onRest]
        exact boxed j onRest
    · rw [joined]
      have restRequired : totalLo - value ≤ rest := le_max_right _ _
      have restAllowed : rest ≤ totalHi - value :=
        max_le (by linarith only [hHigh.2]) (sub_le_sub_right totalOrdered value)
      exact ⟨by linarith only [restRequired], by linarith only [restAllowed]⟩

end GeoLean.Numerics.ConservedBoxContraction
