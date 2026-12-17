import Mathlib.Tactic

namespace GeoLean.Numerics.WeatheringBoundary

/-- A positive depth penalty reduces a positive bare-rock supply. -/
theorem production (p d k : ℚ) (hp : 0 < p) (hd : 0 < d) (hk : 0 < k) :
    p / (1+k*d) < p := by
  have h : 0 < 1+k*d := by positivity
  rw [div_lt_iff₀ h]
  nlinarith [mul_pos hp (mul_pos hk hd)]

theorem solid_and_store (soil store newRock dust tillage erosion dissolved exported : ℚ) :
    (soil+newRock+dust-erosion-dissolved-tillage) + (store+erosion-exported)
       + exported+dissolved+tillage = soil+store+newRock+dust := by ring

/-- The carrier transferred between shallow and deeper soil cancels. -/
theorem two_layers (shallow deep flow : ℚ) :
    (shallow-flow)+(deep+flow) = shallow+deep := by ring

/-- x is Mg silicate, y carbonic dissolution of calcite, z sulfuric
dissolution of calcite and b sodium sulfate background, all in mol. -/
theorem electroneutral (x y z b : ℚ) :
    2*x+2*(y+z)+2*b = 2*(x+y)+2*(z+b) := by ring

def net (x y z precip late burial oxidation hidden refractory gas : ℚ) :=
  2*x+y-z-precip-late+burial-oxidation-hidden-refractory-gas

theorem carbon (x y z precip late burial oxidation hidden refractory gas : ℚ) :
    net x y z precip late burial oxidation hidden refractory gas +
      (y+z) + oxidation + hidden + refractory + gas =
      burial + precip + (2*(x+y)-2*precip-late) := by
  unfold net
  ring

theorem equal_cations (x y z b : ℚ) :
    net x y z (x+y) 0 0 0 0 b 0 = x-z-b := by
  unfold net
  ring

/-- With six moles of available calcite, diverting a fraction s
to sulfuric acid leaves the same river Ca and can reverse the sign. -/
theorem reversal (s : ℚ) :
    (0 < net 4 (6-6*s) (6*s) (10-6*s) 0 1 1 0 1 0) ↔ s < 1/2 := by
  unfold net
  constructor <;> intro h <;> linarith

theorem secondary_return (r : ℚ) :
    (0 < net 4 6 0 5 (10*r) 1 1 0 1 0) ↔ r < 4/5 := by
  unfold net
  constructor <;> intro h <;> linarith

theorem examples :
    net 4 6 0 10 0 1 1 0 1 0 = 3 ∧
    net 4 0 6 4 0 1 1 0 1 0 = -3 := by
  norm_num [net]

end GeoLean.Numerics.WeatheringBoundary
