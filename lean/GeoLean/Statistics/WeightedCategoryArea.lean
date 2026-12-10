import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

/-!
# Weighted areas for classified spatial records

Cell weights represent nonoverlapping observed areas. A classification
partitions the domain and a fixed denominator lets disagreements be
bounded by the total area of cells that changed class.
-/

namespace GeoLean.Statistics.WeightedCategoryArea

open scoped BigOperators

variable {Cell Category : Type*} [Fintype Cell] [DecidableEq Category]

noncomputable def areaOf (area : Cell → ℝ) (classify : Cell → Category) (category : Category) : ℝ :=
  ∑ i, if classify i = category then area i else 0

noncomputable def share (area : Cell → ℝ) (classify : Cell → Category) (category : Category) : ℝ :=
  areaOf area classify category / (∑ i, area i)

noncomputable def disagreementArea (area : Cell → ℝ) (classify reference : Cell → Category) : ℝ :=
  ∑ i, if classify i = reference i then 0 else area i

theorem areas_sum_total [Fintype Category] (area : Cell → ℝ) (classify : Cell → Category) :
    (∑ c, areaOf area classify c) = ∑ i, area i := by
  unfold areaOf
  rw [Finset.sum_comm]
  simp [eq_comm]

theorem share_nonnegative_le_one (area : Cell → ℝ) (classify : Cell → Category) (category : Category)
    (harea : ∀ i, 0 ≤ area i) (htotal : 0 < ∑ i, area i) :
    0 ≤ share area classify category ∧ share area classify category ≤ 1 := by
  unfold share areaOf
  refine ⟨div_nonneg (Finset.sum_nonneg (fun i _ => ?_)) htotal.le, ?_⟩
  · split <;> simp [harea]
  · rw [div_le_one htotal]
    exact Finset.sum_le_sum (fun i _ => by split <;> simp [harea])

theorem shares_sum_one [Fintype Category] (area : Cell → ℝ) (classify : Cell → Category)
    (htotal : (∑ i, area i) ≠ 0) : (∑ c, share area classify c) = 1 := by
  simp only [share, ← Finset.sum_div, areas_sum_total, div_self htotal]

theorem area_abs_sub_le (area : Cell → ℝ) (classify reference : Cell → Category)
    (category : Category) (harea : ∀ i, 0 ≤ area i) :
    |areaOf area classify category - areaOf area reference category| ≤
      disagreementArea area classify reference := by
  unfold areaOf disagreementArea
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  by_cases heq : classify i = reference i
  · simp [heq]
  · rw [if_neg heq]
    by_cases hclass : classify i = category <;> by_cases href : reference i = category
    · exact (heq (hclass.trans href.symm)).elim
    · simp [hclass, href, abs_of_nonneg (harea i)]
    · simp [hclass, href, abs_of_nonneg (harea i)]
    · simp [hclass, href, harea i]

theorem share_abs_sub_le (area : Cell → ℝ) (classify reference : Cell → Category)
    (category : Category) (harea : ∀ i, 0 ≤ area i) (htotal : 0 < ∑ i, area i) :
    |share area classify category - share area reference category| ≤
      disagreementArea area classify reference / ∑ i, area i := by
  unfold share
  rw [← sub_div, abs_div, abs_of_pos htotal]
  exact div_le_div_of_nonneg_right (area_abs_sub_le area classify reference category harea) htotal.le

section SphericalGrid

/-- The spherical area formula for a latitude-longitude cell with its
center latitude, latitude half-width and longitude width in radians.
A common constant factor cancels from area fractions on a regular grid. -/
theorem spherical_cell_area_factor (radius longitudeWidth center halfWidth : ℝ) :
    radius^2 * longitudeWidth *
        (Real.sin (center + halfWidth) - Real.sin (center - halfWidth)) =
      (2 * radius^2 * longitudeWidth * Real.sin halfWidth) * Real.cos center := by
  rw [Real.sin_add, Real.sin_sub]
  ring

end SphericalGrid

#print axioms areas_sum_total
#print axioms share_nonnegative_le_one
#print axioms shares_sum_one
#print axioms area_abs_sub_le
#print axioms share_abs_sub_le
#print axioms spherical_cell_area_factor

end GeoLean.Statistics.WeightedCategoryArea
