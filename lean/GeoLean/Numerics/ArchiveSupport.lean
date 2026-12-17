import Mathlib.Tactic

namespace GeoLean.Numerics.ArchiveSupport

theorem paired (x l h a b c d : ℚ) (lo : l ≤ x) (hi : x ≤ h)
    (ha : a ≤ x) (hb : x ≤ b) (hc : c ≤ x) (hd : x ≤ d) :
    max l (max a c) ≤ min h (min b d) :=
  (max_le lo (max_le ha hc)).trans (le_min hi (le_min hb hd))

theorem marginal_mismatch (x : ℚ) (a : x ≤ 1/3) (b : 1-x ≤ 1/3) :
    False := by linarith

theorem endpoint (x : ℚ) (h : 3/4 ≤ x) (hu : 1/5 + 4/5*x ≤ 4/5) :
    x = 3/4 := by linarith

theorem point_mass_issue (a : ℚ) : a ≤ a ∧ a-a = 0 := ⟨le_rfl, sub_self a⟩

theorem carry (s d e u v : ℚ) :
    (s+d-e)+u-v = s+(d+u)-(e+v) := by ring

end GeoLean.Numerics.ArchiveSupport
