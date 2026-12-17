import Mathlib.Tactic

namespace GeoLean.Numerics.PlumeContrast

theorem concentration (c f : ℚ) (positive : 0 ≤ c) (hf : 1/4 ≤ f)
    (hg : f ≤ 1/2) (hy : f*c = 1/2) : 1 ≤ c ∧ c ≤ 2 := by
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right hg positive]
  · nlinarith [mul_le_mul_of_nonneg_right hf positive]

theorem complementary (c f : ℚ) : f*c+(1-f)*c = c := by ring

theorem work_ambiguous :
    (1:ℚ)/2 * 1 = (1:ℚ)/4 * 2 ∧ 4*(1:ℚ) < 6 ∧ 6 < 4*(2:ℚ) := by norm_num

theorem ledger (ice water rock melt freeze exchange uptake plume : ℚ) :
    ice + water + rock =
      (ice-melt+freeze)+(water+melt-freeze+exchange-uptake-plume)+
      (rock-exchange+uptake)+plume := by ring

theorem complementary_lower (c y h top : ℚ) (a : y ≤ c*h) (b : y ≤ top) :
    c - min top (c*h) ≤ c - y := sub_le_sub_left (le_min b a) c

end GeoLean.Numerics.PlumeContrast
