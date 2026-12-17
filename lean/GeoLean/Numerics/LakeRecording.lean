import Mathlib.Tactic

namespace GeoLean.Numerics.LakeRecording

/-- Equal volume paired exchange is conservative for each extensive tracer.
Use heat or tracer inventory before conversion to concentrations. -/
def mix (u v f : ℚ) := (1-f)*u+f*v

theorem conservation (u v f : ℚ) :
    mix u v f + mix v u f = u+v := by unfold mix; ring

theorem damping (u v f : ℚ) :
    mix u v f - mix v u f = (1-2*f)*(u-v) := by unfold mix; ring

theorem temperature_alias (t f : ℚ) : mix t t f = t := by unfold mix; ring

/-- With 8 and 1 kg in 1000 m³ each and 1 kg bottom consumption,
a 2 mg/L strict threshold switches at exchange fraction 2/7.
This calculation assumes enough oxygen for the stated demand. -/
theorem oxygen_switch (f : ℚ) : mix 1 8 f - 1 < 2 ↔ f < 2/7 := by
  unfold mix
  constructor <;> intro h <;> linarith

theorem oxygen_pair : mix 1 8 (1/2) - 1 = 7/2 ∧ mix 1 8 0 - 1 = 0 := by
  norm_num [mix]

/-- For unequal dry masses the marker must be normalized after mixing.
This determinant gives the sign of the observed contrast whenever
both dry totals are positive. -/
theorem marker_determinant (p q u v f : ℚ) :
    mix p q f * mix v u f - mix q p f * mix u v f =
      (1-2*f)*(p*v-q*u) := by unfold mix; ring

/-- Equal mixing destroys order even under unequal sample masses. -/
theorem chronology_alias (u v a b : ℚ) :
    mix (u*a) (v*b) (1/2) / mix u v (1/2) =
      mix (v*b) (u*a) (1/2) / mix v u (1/2) := by
  have hm (x y : ℚ) : mix x y (1/2) = mix y x (1/2) := by unfold mix; ring
  rw [hm (u*a) (v*b), hm u v]

/-- The midpoint pair of a two-period record separated by thirty days
has no guaranteed order once the two uncertainty bands touch. -/
theorem ordered_example (r : ℚ) :
    mix 45 15 (1/4) - r > mix 15 45 (1/4) + r ↔ r < 15/2 := by
  unfold mix
  constructor <;> intro h <;> linarith

theorem signal_example :
    1000 * mix 1 0 (1/4) / mix 10 10 (1/4) = 75 ∧
    1000 * mix 0 1 (1/4) / mix 10 10 (1/4) = 25 := by norm_num [mix]

end GeoLean.Numerics.LakeRecording
