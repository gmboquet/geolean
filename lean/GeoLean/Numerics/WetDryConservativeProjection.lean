import GeoLean.Numerics.JointWidthBedProjection
import Mathlib.Tactic

/-!
# Conservative flux and interval differences through zero wet depth

The velocity is an independently bounded coordinate. Neither the flux
definition nor the dry state result divides by the wetted area.
-/

namespace GeoLean.Numerics.WetDryConservativeProjection

def waterFlux (widthRatio depth velocity : ℝ) : ℝ :=
  widthRatio * depth * velocity

def axialFlux (gravity widthRatio depth velocity : ℝ) : ℝ :=
  widthRatio * (depth * velocity ^ 2 + gravity * depth ^ 2 / 2)

theorem dry_fluxes_zero (gravity widthRatio velocity : ℝ) :
    waterFlux widthRatio 0 velocity = 0 ∧ axialFlux gravity widthRatio 0 velocity = 0 := by
  simp [waterFlux, axialFlux]

theorem bounded_velocity_gives_water_cone
    (widthRatio depth velocity cap : ℝ)
    (nonnegativeWidth : 0 ≤ widthRatio) (wetDepth : 0 ≤ depth) (bounded : |velocity| ≤ cap) :
    |waterFlux widthRatio depth velocity| ≤ widthRatio * depth * cap := by
  have area : 0 ≤ widthRatio * depth := mul_nonneg nonnegativeWidth wetDepth
  simpa [waterFlux, abs_mul, abs_of_nonneg nonnegativeWidth, abs_of_nonneg wetDepth] using
    mul_le_mul_of_nonneg_left bounded area

theorem bounded_kinetic_flux
    (widthRatio depth velocity cap : ℝ)
    (nonnegativeWidth : 0 ≤ widthRatio) (wetDepth : 0 ≤ depth) (bounded : |velocity| ≤ cap) :
    0 ≤ widthRatio * depth * velocity ^ 2 ∧ widthRatio * depth * velocity ^ 2 ≤ widthRatio * depth * cap ^ 2 := by
  have area : 0 ≤ widthRatio * depth := mul_nonneg nonnegativeWidth wetDepth
  have capNonnegative := (abs_nonneg velocity).trans bounded
  have powers := (pow_le_pow_iff_left₀ (abs_nonneg velocity) capNonnegative (by decide : (2 : ℕ) ≠ 0)).2 bounded
  rw [sq_abs] at powers
  exact ⟨mul_nonneg area (sq_nonneg velocity), mul_le_mul_of_nonneg_left powers area⟩

/-- A fixed interface may have different limiting states. If their
physical flux is common, the same signed value cancels between cells. -/
theorem shared_internal_flux_cancels (leftIn common rightOut leftSource rightSource : ℝ) :
    (leftIn - common + leftSource) + (common - rightOut + rightSource) =
      leftIn - rightOut + (leftSource + rightSource) := by
  ring

/-- Compare an already issued state with a conservative physical
closing image without assuming differentiability of the numerical field. -/
theorem signed_closing_error
    {openingLow openingHigh incrementLow incrementHigh opening increment closing issued : ℝ}
    (initial : openingLow ≤ opening ∧ opening ≤ openingHigh)
    (impulse : incrementLow ≤ increment ∧ increment ≤ incrementHigh)
    (physicalBalance : closing = opening + increment) :
    openingLow + incrementLow - issued ≤ closing - issued ∧
      closing - issued ≤ openingHigh + incrementHigh - issued := by
  constructor <;> linarith only [initial.1, initial.2, impulse.1, impulse.2, physicalBalance]

end GeoLean.Numerics.WetDryConservativeProjection
