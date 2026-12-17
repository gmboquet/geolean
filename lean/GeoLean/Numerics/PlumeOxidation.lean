import Mathlib.Tactic

namespace GeoLean.Numerics.PlumeOxidation

def fourth (x : ℚ) := 1-x+x^2/2-x^3/6+x^4/24
def fifth (x : ℚ) := fourth x-x^5/120

theorem one_sided (x : ℚ) (hx : 0 ≤ x) :
    fifth x ≤ fourth x := by
  unfold fifth
  exact sub_le_self _ (by positivity)

/-- The bracket for the real decay factor is a separate analytic premise. -/
theorem loss_bound (v f l u : ℚ) (hv : 0 ≤ v) (hl : l ≤ f) (hu : f ≤ u) :
    v*(1-u) ≤ v-v*f ∧ v-v*f ≤ v*(1-l) := by
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hv, mul_le_mul_of_nonneg_left hu hv]

theorem split (x l u : ℚ) (hl : 0 ≤ l) (ha : l ≤ x) (hb : x ≤ u) :
    l*l ≤ x*x ∧ x*x ≤ u*u := by
  have hx : 0 ≤ x := le_trans hl ha
  exact ⟨mul_self_le_mul_self hl ha, mul_self_le_mul_self hx hb⟩

theorem exchange (a b f : ℚ) :
    ((1-f)*a+f*b) + ((1-f)*b+f*a) = a+b := by ring

theorem tracer (opening supply production transport loss : ℚ) :
    let closing := opening + supply + production + transport - loss
    closing-opening+loss = supply+production+transport := by
  dsimp
  ring

theorem compensation (opening supply transport loss shift : ℚ) :
    opening+(supply+shift)+transport-(loss+shift) = opening+supply+transport-loss := by ring

theorem post_issue {release receipt fused ready cut : ℤ}
    (a : release ≤ receipt) (b : receipt ≤ fused) (c : fused ≤ ready)
    (d : ready ≤ cut) (e : cut ≤ 0) : release ≤ 0 := by omega

theorem ozone (f : ℚ) (ha : fifth 1 ≤ f) (hb : f ≤ fourth 1) :
    let ozone := 60+8*(1-f)
    (129:ℚ)/2 < ozone ∧ ozone ≤ 976/15 ∧ (60:ℚ)+8/2 ≤ 129/2 := by
  norm_num [fifth, fourth] at ha hb
  dsimp
  constructor
  · linarith
  · constructor <;> linarith

theorem opposite_mass :
    (1:ℚ)/2 < (3/4)*(1:ℚ)*(3/4) ∧ (3:ℚ)/4*(3/4) < 3/5 := by norm_num

end GeoLean.Numerics.PlumeOxidation
