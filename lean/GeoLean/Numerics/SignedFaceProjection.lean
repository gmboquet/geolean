import GeoLean.Continuum.LocalFieldToCellBalance
import GeoLean.Numerics.PointCellMean
import Mathlib.Tactic

/-!
# Signed defects between physical and central dissipative face fluxes

The same physical face state is used in the two neighboring cell balances.
The physical state, cell means, and bounds on displacements are supplied by
the original problem. The lemmas separate face consistency from a stability
or existence argument for a projected trajectory.
-/

namespace GeoLean.Numerics.SignedFaceProjection

/-- The common-face displacement rewrites a left/right jump. -/
theorem stateJump_eq_face_offsets (face left right : ℝ) :
    right - left = (face - left) - (face - right) := by
  ring

/-- The conservative central-dissipative face formula with a physical trace. -/
theorem signed_face_defect (physical leftFlux rightFlux speed leftState rightState : ℝ) :
    physical - (leftFlux + rightFlux - speed * (rightState - leftState)) / 2 =
      ((physical - leftFlux) + (physical - rightFlux) + speed * (rightState - leftState)) / 2 := by
  ring

/-- The wet flat-bed momentum flux has an exact signed difference formula. -/
theorem wet_momentum_flux_difference (g hf h qf q : ℝ) (hf_ne : hf ≠ 0) (h_ne : h ≠ 0) :
    (qf ^ 2 / hf + g * hf ^ 2 / 2) - (q ^ 2 / h + g * h ^ 2 / 2) =
      (qf - q) * (qf + q) / hf - q ^ 2 * (hf - h) / (hf * h) + g * (hf - h) * (hf + h) / 2 := by
  field_simp [hf_ne, h_ne] <;> ring

/-- A face bound scales with its input consistency bounds. This does not bound
the spatial divergence uniformly after division by the cell length. -/
theorem abs_signed_face_defect_le (physical leftFlux rightFlux speed leftState rightState a b c m : ℝ)
    (leftBound : |physical - leftFlux| ≤ a) (rightBound : |physical - rightFlux| ≤ b)
    (jumpBound : |rightState - leftState| ≤ c) (speedBound : |speed| ≤ m) :
    |physical - (leftFlux + rightFlux - speed * (rightState - leftState)) / 2| ≤
      (a + b + m * c) / 2 := by
  rw [signed_face_defect, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    |(physical - leftFlux) + (physical - rightFlux) + speed * (rightState - leftState)| ≤
        |(physical - leftFlux) + (physical - rightFlux)| + |speed * (rightState - leftState)| :=
      abs_add_le _ _
    _ ≤ (|(physical - leftFlux)| + |(physical - rightFlux)|) + m * c := by
      rw [abs_mul]
      exact add_le_add (abs_add_le _ _)
        (mul_le_mul speedBound jumpBound (abs_nonneg _) ((abs_nonneg _).trans speedBound))
    _ ≤ a + b + m * c := add_le_add_right (add_le_add leftBound rightBound) _

/-- Before time integration, the internal face deficits affect a cell only
through the conservative divergence. Source and terminal differences remain
independent of this face identity. -/
theorem projected_spatial_rate (physicalLeft physicalRight numericalLeft numericalRight length : ℝ) :
    (physicalLeft - physicalRight) / length - (numericalLeft - numericalRight) / length =
      ((physicalLeft - numericalLeft) - (physicalRight - numericalRight)) / length := by
  rw [← sub_div]
  congr 1
  ring

end GeoLean.Numerics.SignedFaceProjection
