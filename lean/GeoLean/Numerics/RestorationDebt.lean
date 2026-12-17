import Mathlib.Tactic

namespace GeoLean.Numerics.RestorationDebt

theorem resource_tradeoff (g h water use : ℚ) (hu : 0 < use) (hgh : g < h) :
    water-use*h < water-use*g := by
  linarith [mul_lt_mul_of_pos_left hgh hu]

theorem composition (f a b : ℚ) :
    f+(1-f)*a+(1-(f+(1-f)*a))*b =
      f+(1-f)*b+(1-(f+(1-f)*b))*a := by ring

theorem maintenance (c : ℚ) :
    (c + 2*(5/8) + 2*(5/8)) - (c + 2*(1/4) + 2*(5/8)) = 3/4 := by ring

theorem discriminator (a b r : ℚ) (gap : 2*r < b-a) :
    a+r < b-r := by linarith

theorem three_seasons (r : ℚ) (h : r < 3/8) :
    (2:ℚ)*(1/2)^3 + r < 1-r := by linarith

theorem terminal_tie (a b t c : ℚ) (h : a < b) (hb : b ≤ t) :
    (t-a) + max 0 (t-c) > (t-b) + max 0 (t-c) ∧ 0 ≤ t-b := by
  constructor <;> linarith

end GeoLean.Numerics.RestorationDebt
