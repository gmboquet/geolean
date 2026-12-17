import Mathlib.Tactic

namespace GeoLean.Historical.ProxyResponse

/-- Dates increase into the future. Subtract the physical response
delay before estimating the lag of the underlying transition. -/
def lag (a b da db common : ℚ) :=
  (b + common - db) - (a + common - da)

theorem relative (a b da db c : ℚ) :
    lag a b da db c = (b-a) - (db-da) := by
  unfold lag
  ring

theorem duration (a b delay offset : ℚ) :
    (b+offset-delay)-(a+offset-delay) = b-a := by ring

theorem envelope (a b da db c ea eb ra rb : ℚ)
    (ha : -ra ≤ ea ∧ ea ≤ ra) (hb : -rb ≤ eb ∧ eb ≤ rb) :
    lag a b da db c - (ra+rb) ≤ lag (a+ea) (b+eb) da db c ∧
    lag (a+ea) (b+eb) da db c ≤ lag a b da db c + (ra+rb) := by
  unfold lag
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem direction (delta ra rb resolution : ℚ) :
    resolution < delta-(ra+rb) ↔ ra+rb < delta-resolution := by
  constructor <;> intro h <;> linarith

theorem opposite (c : ℚ) :
    lag 22 40 2 8 c = 12 ∧ lag (22+12) (40-12) 2 8 c = -12 := by
  unfold lag
  constructor <;> ring

theorem strict_lead (t late onset early required : ℚ)
    (ht : t ≤ late) (ho : early ≤ onset) (h : required < early-late) :
    required < onset-t := by linarith

/-- Same observed edges from different delays and physical lags. -/
theorem equivalent_markers :
    (20:ℚ)+2 = 22 ∧ (32:ℚ)+8 = 40 ∧
    (21:ℚ)+1 = 22 ∧ (19:ℚ)+21 = 40 ∧
    (20:ℚ) < 32 ∧ (19:ℚ) < 21 := by norm_num

theorem exposed_hull :
    (11554:ℚ)-11851 = -297 ∧ (11752:ℚ)-11728 = 24 := by norm_num

end GeoLean.Historical.ProxyResponse
