import Mathlib.Tactic

namespace GeoLean.Numerics.FaultBranch

theorem terminal (energy barrier fraction : ℚ) :
    energy - barrier - fraction * (energy - barrier)
      - (1 - fraction) * (energy - barrier) = 0 := by ring

theorem retain_at_threshold {energy barrier : ℚ} (h : energy = barrier) :
    ¬ energy > barrier := by linarith

def quiet (weight : ℚ) := (1-weight) * (1/2) + weight * (1/3)

theorem less_quiet {u v : ℚ} (h : u < v) : quiet v < quiet u := by
  unfold quiet
  linarith

theorem opposite_direction :
    (1-(3:ℚ)/4)^2 < (1-(1:ℚ)/4)^2 ∧ quiet (3/4) / quiet (1/4) = 9/11 := by
  norm_num [quiet]

theorem lost_mixture :
    quiet (1/4) ≠ (1:ℚ)/(1+(3/4*1+1/4*2)) := by norm_num [quiet]

theorem no_detection (m : ℚ) : 1/(1+m*0) = 1 := by simp

end GeoLean.Numerics.FaultBranch
