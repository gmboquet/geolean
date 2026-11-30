import GeoLean.Dynamics.ShallowWaterFlux
import Mathlib.Tactic.NormNum

namespace ShallowWaterFluxFixture

open GeoLean.Dynamics.ShallowWaterFlux

private def opening : Cell := ⟨1, 1/2⟩

private def left : Cell := rusanov 1 2 opening.reflected opening
private def middle : Cell := rusanov 1 2 opening opening
private def right : Cell := rusanov 1 2 opening opening.reflected

/-- A quarter-second step on widths one and two has exact wall, pressure and
local fluxes. The supplied changes include the actual width of each cell. -/
theorem reflectedNonuniformBalance :
    [left, middle, right] = [⟨0, -1/4⟩, ⟨1/2, 3/4⟩, ⟨0, 7/4⟩] ∧
    signedRowResiduals (1/4) left.depth [(middle.depth, -1/8), (right.depth, 1/8)] = [0, 0] ∧
    signedRowResiduals (1/4) left.discharge [(middle.discharge, -1/4), (right.discharge, -1/4)] = [0, 0] := by
  decide +kernel

/-- Equal total discharge can hide cancelling errors in the two cells. -/
theorem balancedForgeryHasTwoLocalErrors :
    let residuals := signedRowResiduals (1/4) left.discharge [(middle.discharge, -1/8), (right.discharge, -3/8)]
    residuals = [1/8, -1/8] ∧ residuals.sum = 0 := by
  decide +kernel

/-- Certify the wave-speed bound along the entire reflected-at-left segment. -/
theorem reflectedSegmentWaveBound (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 1) :
    let h := (1-z) * 1 + z * 1
    let q := (1-z) * (-(1/2)) + z * (1/2)
    |q / h| + Real.sqrt h ≤ 2 := by
  simpa only [one_mul] using
    face_signal_sound z 1 1 (-(1/2)) (1/2) 1 1 (1/2) 2 lo hi
      (by norm_num) (by norm_num) le_rfl le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)

#print axioms reflectedNonuniformBalance
#print axioms balancedForgeryHasTwoLocalErrors
#print axioms reflectedSegmentWaveBound

end ShallowWaterFluxFixture
