import Mathlib.Tactic

namespace GeoLean.Numerics.CirculationRisk

def mix (w dry wet : ℚ) := (1-w)*dry+w*wet

theorem decompose (w v d e a b : ℚ) :
    mix v a b - mix w d e =
    (mix w a b - mix w d e)+(v-w)*(b-a) := by
  unfold mix
  ring

theorem closure (p i e r old : ℚ) :
    p+i-e-r-((old+p+i-e-r)-old) = 0 := by ring

theorem ratio (p q : ℚ) (hp : 0 < p) :
    q/p - 1 = (q-p)/p := by
  field_simp
  <;> ring

theorem no_multiplier (q : ℚ) (hq : 0 < q) :
    ¬ ∃ x : ℚ, x*0 = q := by
  rintro ⟨x,h⟩
  simp only [mul_zero] at h
  exact hq.ne h

theorem shared_offset (s u v b e : ℚ)
    (hs : |s| ≤ b) (hu : |u| ≤ e) (hv : |v| ≤ e) :
    |((1/5+s+v)-(3/5+s+u)/2) + 1/10| ≤ (b+3*e)/2 := by
  obtain ⟨s₁,s₂⟩ := abs_le.mp hs
  obtain ⟨u₁,u₂⟩ := abs_le.mp hu
  obtain ⟨v₁,v₂⟩ := abs_le.mp hv
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem upper_witness (b e : ℚ) :
    (1/5+b+e)-(3/5+b-e)/2 = -1/10+(b+3*e)/2 := by ring

theorem lower_witness (b e : ℚ) :
    (1/5-b-e)-(3/5-b+e)/2 = -1/10-(b+3*e)/2 := by ring

theorem at_boundary (b e : ℚ) (h : b+3*e = 1/5) :
    1/5+b+e = (3/5+b-e)/2 := by linarith

end GeoLean.Numerics.CirculationRisk
