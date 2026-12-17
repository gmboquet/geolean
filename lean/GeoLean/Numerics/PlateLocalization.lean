import Mathlib.Tactic

namespace GeoLean.Numerics.PlateLocalization

/-- With a positive effective viscosity and common imposed traction
the dissipated energy is work on the moving boundaries. -/
theorem work {ηw ηe : ℚ} (hw : 0 < ηw) (he : 0 < ηe) (τ width dt : ℚ) :
    τ * (width * (τ / ηw) * dt + width * (τ / ηe) * dt) =
      (ηw * (τ / ηw)^2 + ηe * (τ / ηe)^2) * width * dt := by
  field_simp [ne_of_gt hw, ne_of_gt he]
  <;> ring

/-- The minimum-displacement and share tests remain true throughout
the rectangle once the unfavourable corner clears both tests. -/
theorem robust {w e wl eh floor q : ℚ} (hw : wl ≤ w) (he : e ≤ eh)
    (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hm : floor ≤ wl) (hs : q * (wl + eh) ≤ wl) :
    floor ≤ w ∧ q * (w + e) ≤ w := by
  have a := mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hw)
  have b := mul_nonneg h0 (sub_nonneg.mpr he)
  exact ⟨hm.trans hw, by linarith⟩

theorem unique {w e q : ℚ} (h : 0 < w + e) (hq : 1/2 < q)
    (hw : q * (w + e) ≤ w) : e < q * (w + e) := by
  have t := mul_lt_mul_of_pos_right hq h
  linarith

/-- For a 3 to 1 contrast and a 70 percent threshold the adverse
orientation can just attain the cutoff at a relative bias of 1/8. -/
theorem orientation (d : ℚ) :
    (7/10 * (3*(1-d) + (1+d)) ≤ 3*(1-d)) ↔ d ≤ 1/8 := by
  constructor <;> intro h <;> linarith

/-- Swapping the two corridors need not change the chemical proxy. -/
theorem mirrored (upper deep : ℚ) :
    upper + (deep-upper)*(3/(3+1)) = upper + (deep-upper)*(3/(1+3)) := by ring

/-- Independent per-stage offsets can be spurious explanations. -/
theorem shared_shift (x : ℚ) :
    ¬ (510 + x = 520 ∧ 570 + x = 560) := by
  rintro ⟨h,k⟩
  linarith

end GeoLean.Numerics.PlateLocalization
