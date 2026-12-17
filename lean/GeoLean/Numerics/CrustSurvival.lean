import Mathlib.Tactic

namespace GeoLean.Numerics.CrustSurvival

theorem preservation_alias :
    (4:ℚ)/(1+0*4) = 8/(1+(1/4)*4) ∧
    (4:ℚ)+4 = 8 ∧ (8:ℚ)+4-4 = 8 := by norm_num

theorem archive_age :
    ((1:ℚ)+4)/(3+1+4) = 5/8 ∧ (4:ℚ)/(3+1+4) = 1/2 := by norm_num

theorem internal_reworking (a b d e r : ℚ) :
    (a-d-r)+(b-e+r)+d+e = a+b := by ring

theorem region_bounds (x a b omega lo hi : ℚ) (ha : a ≤ x) (hb : x ≤ b)
    (hu : 0 ≤ omega) (hl : lo ≤ hi) :
    a+omega*lo ≤ x+omega*hi ∧ x+omega*lo ≤ b+omega*hi := by
  have h := mul_le_mul_of_nonneg_left hl hu
  constructor <;> linarith

end GeoLean.Numerics.CrustSurvival
