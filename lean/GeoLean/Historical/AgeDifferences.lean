import Mathlib.Tactic

namespace GeoLean.Historical.AgeDifferences

/-- All ages increase toward the past. Both dates use the same signed
    offset, equal to true age minus laboratory report. -/
theorem shared_offset {a b δ l₁ u₁ l₂ u₂ : ℚ}
    (ha : l₁ ≤ a - δ ∧ a - δ ≤ u₁) (hb : l₂ ≤ b - δ ∧ b - δ ≤ u₂) :
    l₁ - u₂ ≤ a - b ∧ a - b ≤ u₁ - l₂ := by
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem upper_conflict {a b δ l₁ u₂ limit : ℚ}
    (ha : l₁ ≤ a - δ) (hb : b - δ ≤ u₂)
    (h : a - b ≤ limit) (gap : limit < l₁ - u₂) : False := by
  linarith

/-- Bounds can be composed on a path, including a path through a clock. -/
theorem compose {a b c u v : ℚ} (h₁ : b - a ≤ u) (h₂ : c - b ≤ v) :
    c - a ≤ u + v := by
  linarith

theorem negative_loop {a bound : ℚ} (loop : a - a ≤ bound) (bad : bound < 0) :
    False := by linarith

variable {ι : Type}

/-- A finite distance row, recentered on the calendar origin. -/
def age (d : ι → ι → ℚ) (root origin k : ι) : ℚ := d root k - d root origin

theorem admissible_row (d : ι → ι → ℚ)
    (triangle : ∀ i j k, d i k ≤ d i j + d j k)
    (root origin i j : ι) :
    age d root origin j - age d root origin i ≤ d i j := by
  unfold age
  linarith [triangle root i j]

/-- Taking the two endpoints as roots gives both extrema. -/
theorem attained (d : ι → ι → ℚ) (diag : ∀ i, d i i = 0)
    (origin i j : ι) :
    age d i origin j - age d i origin i = d i j ∧
    age d j origin j - age d j origin i = -d j i := by
  unfold age
  rw [diag i, diag j]
  constructor <;> ring

/-- Mixing complete histories within a single set of linear constraints
    preserves every upper difference. -/
theorem mixture {a b c d u t : ℚ} (h₁ : b - a ≤ u) (h₂ : d - c ≤ u)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    (t*b + (1-t)*d) - (t*a + (1-t)*c) ≤ u := by
  linarith [mul_le_mul_of_nonneg_left h₁ lo,
    mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hi)]

theorem missed_possible {p s : ℚ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hs : 0 ≤ s) (hs' : s < 1) : 0 < 1 - p*s ∧ 1 - p*s ≤ 1 := by
  constructor <;> nlinarith [mul_nonneg hp hs, mul_le_mul_of_nonneg_right hp' hs]

end GeoLean.Historical.AgeDifferences
