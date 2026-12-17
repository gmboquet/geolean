import Mathlib.Tactic

namespace GeoLean.Numerics.MineralMixture

theorem wet_response (m a b : ℚ) (hm : 0 < m) (ha : 0 < a) (hab : a < b) :
    1 - m / a < 1 - m / b := by
  have hb : 0 < b := lt_trans ha hab
  have h : m / b < m / a := (div_lt_div_iff₀ hb ha).2 (mul_lt_mul_of_pos_left hab hm)
  linarith

theorem internal_transfer (fine coarse moved : ℚ) :
    (fine-moved)+(coarse+moved) = fine+coarse := by ring

theorem residual_sum (f c t ef ec df dc sf sc : ℚ) :
    (f-t-ef-df-sf)+(c+t-ec-dc-sc) =
    f+c-(ef+ec)-(df+dc)-(sf+sc) := by ring

/-- r kg rich, 16-r kg poor. Equal fine shares. After aggregation,
three eighths of each mineral are fine, five eighths coarse. -/
def optical (r : ℚ) :=
  (200*(3/8)*(1/2)*(r+(16-r))+100*(5/8)*(1/4)*(r+(16-r)))/10000

def deposition (r : ℚ) := (3/8)*(1/4)*r + (5/8)*(1/2)*r

def dose (r : ℚ) := 100*(deposition r*(4/100)+deposition (16-r)*(8/1000))

theorem same_signal (r : ℚ) :
    optical r = 17/200 ∧ deposition r + deposition (16-r) = 13/2 := by
  unfold optical deposition
  constructor <;> ring

theorem threshold (r : ℚ) : 78/5 < dose r ↔ 8 < r := by
  unfold dose deposition
  constructor <;> intro h <;> linarith

theorem extremes : dose 10 = 91/5 ∧ dose 6 = 13 := by
  norm_num [dose, deposition]

def captured (r : ℚ) := (4/5)*(5/8)*(1/4)*r

theorem catch_resolution (e : ℚ) :
    captured 6 + e < captured 10 - e ↔ e < 1/4 := by
  unfold captured
  constructor <;> intro h <;> linarith

theorem tie : captured 6 + 1/4 = 1 ∧ captured 10 - 1/4 = 1 := by
  norm_num [captured]

theorem more_accurate_marginal (w : ℚ) :
    w*(3/10) + (1-w)*(1/10) - w*(1-w)*(4/10) - (1-w)^2 =
      (-6*w^2 + 18*w - 9)/10 := by
  ring

end GeoLean.Numerics.MineralMixture
