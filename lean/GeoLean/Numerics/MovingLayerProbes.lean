import Mathlib.Tactic

/-! Exact conditional results for alternative layered profiles. No wave or transport law is assumed. -/

namespace GeoLean.Numerics.MovingLayerProbes

def affine (a b t : ℚ) : ℚ := (1-t)*a + t*b

/-- Minimum thickness at the endpoints suffices for affine motion. -/
theorem moving_gap {l₀ r₀ l₁ r₁ d t : ℚ}
    (ht : 0 ≤ t) (hu : t ≤ 1)
    (ha : d ≤ r₀ - l₀) (hb : d ≤ r₁ - l₁) :
    d ≤ affine r₀ r₁ t - affine l₀ l₁ t := by
  unfold affine
  have h₀ := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hu)
  have h₁ := mul_le_mul_of_nonneg_left hb ht
  calc
    d = (1-t)*d + t*d := by ring
    _ ≤ (1-t)*(r₀-l₀) + t*(r₁-l₁) := add_le_add h₀ h₁
    _ = _ := by ring

/-- At fixed whole support an arithmetic mixture depends on the product
of thickness and fast fraction. -/
def integral (total slow fast bed fraction : ℚ) : ℚ :=
  (total - bed)*slow + bed*((1-fraction)*slow + fraction*fast)

theorem ambiguity {total slow fast a b f g : ℚ}
    (he : a*f = b*g) :
    integral total slow fast a f = integral total slow fast b g := by
  unfold integral
  calc
    _ = total*slow + (a*f)*(fast-slow) := by ring
    _ = total*slow + (b*g)*(fast-slow) := by rw [he]
    _ = _ := by ring

theorem observable_product {total slow fast a b f g : ℚ}
    (hc : fast ≠ slow)
    (he : integral total slow fast a f = integral total slow fast b g) :
    a*f = b*g := by
  have h : (a*f - b*g) * (fast - slow) = 0 := by
    calc
      _ = integral total slow fast a f - integral total slow fast b g := by unfold integral; ring
      _ = 0 := sub_eq_zero.mpr he
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hc))

/-- A strictly positive clearance rules out one reading shared by two closed bands. -/
theorem distinct {a b r s : ℚ} (gap : a + r < b - s) :
    ¬ ∃ y : ℚ, |y-a| ≤ r ∧ |y-b| ≤ s := by
  rintro ⟨y,h,k⟩
  linarith only [(abs_le.mp h).2, (abs_le.mp k).1, gap]

/-- The two proposed profiles have the same travel time in microseconds. -/
theorem same_path :
    integral 8 600 200 2 1 = 4000 ∧ integral 8 600 200 4 (1/2) = 4000 := by
  norm_num [integral]

theorem distinct_local :
    ¬ ∃ y : ℚ, |y-400| ≤ 50 ∧ |y-600| ≤ 50 :=
  distinct (by norm_num)

/-- At the critical radius the midpoint satisfies both readings. -/
theorem local_touch :
    ∃ y : ℚ, |y-400| ≤ 100 ∧ |y-600| ≤ 100 := by
  refine ⟨500, ?_, ?_⟩ <;> norm_num

theorem same_repeat :
    ∃ y : ℚ, |y-450| ≤ 50 ∧ |y-525| ≤ 50 := by
  refine ⟨500, ?_, ?_⟩ <;> norm_num

end GeoLean.Numerics.MovingLayerProbes
