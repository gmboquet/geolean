import Mathlib.Tactic

namespace GeoLean.Numerics.MigratingDisk

theorem inward (j l d : ℚ) (hd : 0 ≤ d) (hj : l ≤ j) :
    l ≤ l + (j-l)/(1+d) ∧ l + (j-l)/(1+d) ≤ j := by
  have h : 0 < 1+d := by linarith
  constructor
  · exact le_add_of_nonneg_right (div_nonneg (sub_nonneg.mpr hj) h.le)
  · have hb : (j-l)/(1+d) ≤ j-l := by
      rw [div_le_iff₀ h]
      nlinarith [mul_nonneg (sub_nonneg.mpr hj) hd]
    linarith

theorem torque (total mass outer final secondary far : ℚ) :
    total - (total - mass*outer - secondary*far + mass*(outer-final))
      - mass*final - secondary*far = 0 := by ring

theorem same_volume (c g t : ℚ) :
    c+2*(1-c-g)+3*g = (c+t)+2*(1-c-g-2*t)+3*(g+t) := by ring

theorem separate_tide (c g t : ℚ) :
    ((1-c-g-2*t)+3*(g+t)) - ((1-c-g)+3*g) = t := by ring

theorem common_calibration (a b u v g c : ℚ)
    (h₁ : -g ≤ c) (h₂ : c ≤ g) (h₃ : a-u ≤ c) (h₄ : c ≤ a+u)
    (h₅ : b-v ≤ c) (h₆ : c ≤ b+v) :
    max (-g) (max (a-u) (b-v)) ≤ min g (min (a+u) (b+v)) :=
  le_trans (max_le h₁ (max_le h₃ h₅)) (le_min h₂ (le_min h₄ h₆))

end GeoLean.Numerics.MigratingDisk
