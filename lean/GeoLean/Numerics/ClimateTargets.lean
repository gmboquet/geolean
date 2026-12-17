import Mathlib.Tactic

namespace GeoLean.Numerics.ClimateTargets

theorem fixed_mean (f r : ℚ) : (f*(1+r)+f*(1-r))/2 = f := by ring

theorem rival_history (y f h : ℚ) (hf : 0 < f) :
    (y-h)/f*f+h = y := by
  rw [div_mul_cancel₀ _ hf.ne']
  ring

/-- If the attribution interval straddles a limit, averaging across
the two hypotheses cannot certify agreement. -/
theorem disputed (a b x limit : ℚ) (ha : a*x < limit) (hb : limit ≤ b*x) :
    ¬ (limit ≤ a*x ∧ limit ≤ b*x) ∧ ¬ (a*x < limit ∧ b*x < limit) := by
  exact ⟨fun h => (not_le.mpr ha) h.1, fun h => (not_lt.mpr hb) h.2⟩

/-- The sign check is needed before squaring a separation threshold. -/
theorem power_cut (a b n gap : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a+b)^2 ≤ n*gap^2 ↔
      0 ≤ n*gap^2-a^2-b^2 ∧ 4*a^2*b^2 ≤ (n*gap^2-a^2-b^2)^2 := by
  have h : 0 ≤ 2*a*b := by positivity
  constructor
  · intro g
    have lower : 2*a*b ≤ n*gap^2-a^2-b^2 := by nlinarith
    exact ⟨h.trans lower, by nlinarith only [pow_le_pow_left₀ h lower 2]⟩
  · rintro ⟨s,t⟩
    have z : 2*a*b ≤ n*gap^2-a^2-b^2 := by
      by_contra! hh
      have m := mul_pos (sub_pos.mpr hh) (show 0 < 2*a*b+(n*gap^2-a^2-b^2) by linarith)
      nlinarith only [m,t]
    nlinarith

theorem minimum_shift (x y r : ℚ) (h : x < r) : min x y < r :=
  lt_of_le_of_lt (min_le_left _ _) h

end GeoLean.Numerics.ClimateTargets
