import Mathlib.Tactic

/-! Scalar spectral factors for the zero-start Landweber iteration. -/

namespace GeoLean.General.Landweber

noncomputable def mode (s d step : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - step * s ^ 2) * mode s d step k + step * s * d

theorem zero_mode (d step : ℝ) (k : ℕ) : mode 0 d step k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mode, ih]

/-- The Landweber coefficient is the singular-vector pseudoinverse coefficient
multiplied by a geometric filter. Zero singular values contribute zero. -/
theorem filtered_mode (s d step : ℝ) (nonzero : s ≠ 0) (k : ℕ) :
    mode s d step k = (1 - (1 - step * s ^ 2) ^ k) * d / s := by
  induction k with
  | zero => simp [mode]
  | succ k ih =>
    rw [mode, ih, pow_succ]
    field_simp
    ring

theorem contraction (s step : ℝ) (positive : 0 < step * s ^ 2) (stable : step * s ^ 2 < 2) :
    |1 - step * s ^ 2| < 1 := by
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end GeoLean.General.Landweber
