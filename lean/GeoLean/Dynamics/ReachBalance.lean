import GeoLean.Dynamics.ShallowWaterFlux
import Mathlib.Tactic

/-! Exact finite-volume flux and positivity implications for prismatic reaches.
The admissible wet-state speed bracket and discrete balance are distinct from
stability of the continuum solution. -/
namespace GeoLean.Dynamics.ReachBalance

def depthFlux (leftDepth leftVelocity rightDepth rightVelocity speed : ℝ) : ℝ :=
  (leftDepth * leftVelocity + rightDepth * rightVelocity -
    speed * (rightDepth - leftDepth)) / 2

theorem hydrostatic_depth_step_nonnegative
    (h hLeft hRight neighborLeft neighborRight velocity uLeft uRight
      speedLeft speedRight stepOverLength added removed : ℝ)
    (hL : hLeft ≤ h) (hR : hRight ≤ h)
    (hNL : 0 ≤ neighborLeft) (hNR : 0 ≤ neighborRight)
    (leftOut : 0 ≤ speedLeft - velocity) (rightOut : 0 ≤ speedRight + velocity)
    (leftIn : 0 ≤ speedLeft + uLeft) (rightIn : 0 ≤ speedRight - uRight)
    (stepNonnegative : 0 ≤ stepOverLength) (addedNonnegative : 0 ≤ added)
    (withdrawalLimit : removed ≤ h * (1 - stepOverLength * (speedLeft + speedRight) / 2)) :
    0 ≤ h + stepOverLength *
      (depthFlux neighborLeft uLeft hLeft velocity speedLeft -
        depthFlux hRight velocity neighborRight uRight speedRight) + added - removed := by
  have hmL := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hL leftOut) stepNonnegative
  have hmR := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hR rightOut) stepNonnegative
  have hgainL := mul_nonneg stepNonnegative (mul_nonneg leftIn hNL)
  have hgainR := mul_nonneg stepNonnegative (mul_nonneg rightIn hNR)
  unfold depthFlux
  nlinarith only [hmL, hmR, hgainL, hgainR, addedNonnegative, withdrawalLimit]

def pressure (gravity depth : ℝ) : ℝ := gravity * depth ^ 2 / 2

def reconstructedDepth (surface crest : ℝ) : ℝ := max 0 (surface - crest)

theorem still_lake_face (surface leftBed rightBed gravity speed : ℝ) :
    let crest := max leftBed rightBed
    let faceDepth := reconstructedDepth surface crest
    depthFlux faceDepth 0 faceDepth 0 speed = 0 ∧
      (pressure gravity faceDepth + pressure gravity (reconstructedDepth surface leftBed) -
          pressure gravity faceDepth = pressure gravity (reconstructedDepth surface leftBed)) ∧
      (pressure gravity faceDepth + pressure gravity (reconstructedDepth surface rightBed) -
          pressure gravity faceDepth = pressure gravity (reconstructedDepth surface rightBed)) := by
  simp [depthFlux]

theorem drag_monotone {c a b : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a < b) :
    a + c * a^2 < b + c * b^2 := by
  have hsq : a^2 ≤ b^2 := pow_le_pow_left₀ ha hab.le 2
  have h := mul_le_mul_of_nonneg_left hsq hc
  linarith

theorem drag_root_unique {c a b target : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (aRoot : a + c * a^2 = target) (bRoot : b + c * b^2 = target) :
    a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim ((ne_of_lt (drag_monotone hc ha h)) (aRoot.trans bRoot.symm))
  · exact h
  · exact False.elim ((ne_of_lt (drag_monotone hc hb h)) (bRoot.trans aRoot.symm))

#print axioms hydrostatic_depth_step_nonnegative
#print axioms still_lake_face
#print axioms drag_root_unique

end GeoLean.Dynamics.ReachBalance
