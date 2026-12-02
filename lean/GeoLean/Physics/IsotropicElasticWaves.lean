import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace GeoLean.Physics

/-- Squared P-wave speed for a homogeneous, isotropic, linear elastic medium.
The caller must supply bulk modulus, shear modulus and density in coherent SI
units. This identity does not model anisotropy, attenuation or finite-frequency
full-waveform propagation. -/
noncomputable def isotropicPSpeedSq (bulk shear density : ℝ) : ℝ :=
  (bulk + 4 * shear / 3) / density

/-- Squared S-wave speed under the same homogeneous isotropic assumptions. -/
noncomputable def isotropicSSpeedSq (shear density : ℝ) : ℝ :=
  shear / density

/-- In the zero-shear acoustic approximation the isotropic compressional
speed squared is the bulk-modulus-to-density ratio. This algebraic reduction
does not assert that a particular seismic survey is an acoustic medium. -/
theorem isotropicPSpeedSq_acoustic (bulk density : ℝ) :
    isotropicPSpeedSq bulk 0 density = bulk / density := by
  simp [isotropicPSpeedSq]

theorem isotropicSSpeedSq_pos {shear density : ℝ}
    (hshear : 0 < shear) (hdensity : 0 < density) :
    0 < isotropicSSpeedSq shear density := by
  exact div_pos hshear hdensity

theorem isotropicPSpeedSq_pos {bulk shear density : ℝ}
    (hbulk : 0 < bulk) (hshear : 0 < shear) (hdensity : 0 < density) :
    0 < isotropicPSpeedSq bulk shear density := by
  dsimp [isotropicPSpeedSq]
  apply div_pos _ hdensity
  linarith

/-- The two squared speeds recover the bulk modulus after multiplication by
density. This is the exact constitutive relation checked against the retained
mantle-prior aggregate columns; a numeric receipt must separately check units,
rounding and source custody. -/
theorem isotropic_speed_bulk_identity {bulk shear density : ℝ}
    (hdensity : density ≠ 0) :
    density * (isotropicPSpeedSq bulk shear density -
      4 / 3 * isotropicSSpeedSq shear density) = bulk := by
  dsimp [isotropicPSpeedSq, isotropicSSpeedSq]
  field_simp
  ring

end GeoLean.Physics
