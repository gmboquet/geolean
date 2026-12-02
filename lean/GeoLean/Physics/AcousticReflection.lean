import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace GeoLean.Physics

/-- Normal-incidence acoustic reflection coefficient of two positive P-wave
impedances. This is the single-interface approximation, not a claim about
multiple scattering, oblique incidence, shear waves, or finite precision. -/
noncomputable def normalIncidenceReflectivity (z₁ z₂ : ℝ) : ℝ :=
  (z₂ - z₁) / (z₂ + z₁)

/-- Positive physical impedances force the exact coefficient strictly inside
the passive amplitude bound. Numerical implementations still require a
separate rounding and input-provenance check. -/
theorem normalIncidenceReflectivity_abs_lt_one
    {z₁ z₂ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) :
    |normalIncidenceReflectivity z₁ z₂| < 1 := by
  have hsum : 0 < z₂ + z₁ := add_pos hz₂ hz₁
  apply abs_lt.mpr
  constructor
  · exact (lt_div_iff₀ hsum).2 (by linarith)
  · exact (div_lt_iff₀ hsum).2 (by linarith)

/-- Scaling both impedances by the same positive density does not change the
coefficient. This is the constant-density step in the released generator. -/
theorem normalIncidenceReflectivity_scale
    {z₁ z₂ ρ : ℝ} (hz₁ : 0 < z₁) (hz₂ : 0 < z₂) (hρ : 0 < ρ) :
    normalIncidenceReflectivity (ρ * z₁) (ρ * z₂) =
      normalIncidenceReflectivity z₁ z₂ := by
  have hsum : z₂ + z₁ ≠ 0 := ne_of_gt (add_pos hz₂ hz₁)
  have hρ0 : ρ ≠ 0 := ne_of_gt hρ
  dsimp [normalIncidenceReflectivity]
  field_simp

end GeoLean.Physics
