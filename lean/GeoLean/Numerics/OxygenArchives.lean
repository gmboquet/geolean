import Mathlib.Tactic

namespace GeoLean.Numerics.OxygenArchives

/-- Internal oxygen transfers cancel exactly once. -/
theorem transport (a b c s t u x y z w da db dc : ℚ) :
    (a+s-x-y-da)+(b+t+x-z+w-db)+(c+u+y+z-w-dc) -
      (a+b+c) = s+t+u-da-db-dc := by ring

theorem gradient_bias (a b e : ℚ) :
    (b+e)-(a+e)=b-a := by ring

/-- b and c are the centers of two intervals for the same calibration
offset. Their intersection must also meet the calibration bound. -/
theorem offset_exists (b c r s h : ℚ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hh : 0 ≤ h)
    (bl : -h-r ≤ b) (bu : b ≤ h+r) (cl : -h-s ≤ c) (cu : c ≤ h+s)
    (lo : -(r+s) ≤ c-b) (hi : c-b ≤ r+s) :
    ∃ z : ℚ, -h ≤ z ∧ z ≤ h ∧ b-r ≤ z ∧ z ≤ b+r ∧ c-s ≤ z ∧ z ≤ c+s := by
  refine ⟨max (-h) (max (b-r) (c-s)), le_max_left _ _, ?_,
    le_trans (le_max_left _ _) (le_max_right _ _), ?_,
    le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
  all_goals
    simp only [max_le_iff]
    constructor
    · linarith
    · constructor <;> linarith

theorem affine_image (a d x l u : ℚ) (hx : l ≤ x) (hy : x ≤ u) :
    min (a+d*l) (a+d*u) ≤ a+d*x ∧ a+d*x ≤ max (a+d*l) (a+d*u) := by
  rcases le_total 0 d with hd | hd
  · exact ⟨le_trans (min_le_left _ _) (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hx hd)),
      le_trans (add_le_add (le_refl a) (mul_le_mul_of_nonneg_left hy hd)) (le_max_right _ _)⟩
  · exact ⟨le_trans (min_le_right _ _) (add_le_add (le_refl a) (mul_le_mul_of_nonpos_left hy hd)),
      le_trans (add_le_add (le_refl a) (mul_le_mul_of_nonpos_left hx hd)) (le_max_left _ _)⟩

theorem two_histories (k : ℚ) :
    (11.5-2.5*k)-(10.5-2.5*k)=1 ∧
    (7.75-2.25*k)-(7.25-2.25*k)=1/2 := by constructor <;> ring

end GeoLean.Numerics.OxygenArchives
