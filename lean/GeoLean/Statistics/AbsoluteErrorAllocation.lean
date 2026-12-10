import Mathlib

/-!
# Absolute-error attribution from signed components

Allocating the magnitude of a total signed error proportionally to each
component's magnitude preserves the total and gives nonnegative attributions.
The zero denominator case contains only exact agreement.
-/

namespace GeoLean.Statistics.AbsoluteErrorAllocation

open scoped BigOperators

variable {Component : Type*} [Fintype Component]

noncomputable def mass (e : Component → ℝ) : ℝ := ∑ j, |e j|

noncomputable def attributed (e : Component → ℝ) (j : Component) : ℝ :=
  |e j| * (|∑ k, e k| / mass e)

theorem abs_sum_le_mass (e : Component → ℝ) : |∑ j, e j| ≤ mass e :=
  Finset.abs_sum_le_sum_abs _ _

theorem mass_eq_zero_iff (e : Component → ℝ) : mass e = 0 ↔ ∀ j, e j = 0 := by
  unfold mass
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (e j))]
  simp

theorem attributed_nonneg (e : Component → ℝ) (j : Component) : 0 ≤ attributed e j := by
  unfold attributed mass
  positivity

theorem attributed_le_magnitude (e : Component → ℝ) (j : Component) :
    attributed e j ≤ |e j| := by
  by_cases h : mass e = 0
  · simp [attributed, h]
  · have hmass : 0 < mass e := lt_of_le_of_ne ((abs_nonneg _).trans (abs_sum_le_mass e))
      (Ne.symm h)
    have hratio : |∑ k, e k| / mass e ≤ 1 := by
      rw [div_le_iff₀ hmass, one_mul]
      exact abs_sum_le_mass e
    simpa [attributed] using mul_le_mul_of_nonneg_left hratio (abs_nonneg (e j))

theorem attributed_sum (e : Component → ℝ) : (∑ j, attributed e j) = |∑ j, e j| := by
  by_cases h : mass e = 0
  · have he := (mass_eq_zero_iff e).1 h
    simp [attributed, he]
  · simp only [attributed, ← Finset.sum_mul]
    change mass e * (|∑ k, e k| / mass e) = _
    exact mul_div_cancel₀ _ h

theorem attributed_zero_of_exact (e : Component → ℝ) (h : (∑ j, e j) = 0)
    (j : Component) : attributed e j = 0 := by
  simp [attributed, h]

#print axioms abs_sum_le_mass
#print axioms mass_eq_zero_iff
#print axioms attributed_nonneg
#print axioms attributed_le_magnitude
#print axioms attributed_sum
#print axioms attributed_zero_of_exact

end GeoLean.Statistics.AbsoluteErrorAllocation
