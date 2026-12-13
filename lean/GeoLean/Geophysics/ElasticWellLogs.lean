import GeoLean.Physics.ElasticPlaneMode

/-! # Elastic moduli from compressional and shear sonic logs -/

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- EPBP–OSDU §3.1 Eqs. (1), (3). Apply linear momentum balance to the
longitudinal and transverse modes of the same homogeneous isotropic medium.
p and s are positive P and S slownesses (time/length), rho is density.
Use the standard isotropic constitutive expressions for bulk modulus,
Poisson ratio and Young modulus in terms of the Lamé parameters. -/
theorem dynamic_moduli_from_wave_balance
    {rho p s lame shear : ℝ}
    (rhoPos : 0 < rho) (pPos : 0 < p) (sPos : 0 < s) (separated : p^2 < s^2)
    (longitudinal : PlaneMode rho (lame + 2 * shear) p)
    (transverse : PlaneMode rho shear s) :
    shear = rho / s^2 ∧
    lame + 2 * shear / 3 = rho / p^2 - 4 * (rho / s^2) / 3 ∧
    lame / (2 * (lame + shear)) = (s^2 - 2 * p^2) / (2 * (s^2 - p^2)) ∧
    shear * (3 * lame + 2 * shear) / (lame + shear) =
        rho * (3 * s^2 - 4 * p^2) / (s^2 * (s^2 - p^2)) := by
  have hp := stiffness_of_plane_mode longitudinal pPos
  have hs := (stiffness_of_plane_mode transverse sPos).symm
  have hl : lame = rho / p^2 - 2 * (rho / s^2) := by linarith
  have diff : s^2 - p^2 ≠ 0 := (sub_pos.mpr separated).ne'
  have reduced : rho / p^2 - 2 * (rho / s^2) + rho / s^2 =
      rho * (s^2 - p^2) / (p^2 * s^2) := by
    field_simp [pPos.ne', sPos.ne']
    ring
  rw [hs, hl, reduced]
  refine ⟨rfl, by ring, ?_, ?_⟩
  all_goals
    field_simp [pPos.ne', sPos.ne', rhoPos.ne', diff]
  all_goals ring

#print axioms dynamic_moduli_from_wave_balance

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Statistics.XiaoLearningChecks

/-- Under unit axial strain, transverse strains -ν and vanishing
transverse stress, isotropic Hooke's law gives the E–ν shear formula.
The expression labeled bulk in Eq. (6) agrees with hydrostatic bulk
only at ν = 1/8 in the stable range. -/
theorem printed_bulk_formula_is_shear {young poisson lame shear : ℝ}
    (positiveYoung : 0 < young) (poissonLower : -1 < poisson) (poissonUpper : poisson < 1/2)
    (axialStress : young = lame * (1 - 2 * poisson) + 2 * shear)
    (zeroLateralStress : lame * (1 - 2 * poisson) = 2 * shear * poisson) :
    let printed := young / (2 * (1 + poisson))
    let hydrostaticBulk := lame + 2 * shear / 3
    printed = shear ∧
      young = 3 * (1 - 2 * poisson) * hydrostaticBulk ∧
      (printed = hydrostaticBulk ↔ poisson = 1/8) := by
  dsimp only
  have printedDenominator : 0 < 2 * (1 + poisson) := by linarith
  have shearLaw : young = 2 * (1 + poisson) * shear := by
    linear_combination axialStress + zeroLateralStress
  have bulkLaw : young = 3 * (1 - 2 * poisson) * (lame + 2 * shear / 3) := by
    linear_combination axialStress - 2 * zeroLateralStress
  have printed : young / (2 * (1 + poisson)) = shear := by
    apply (div_eq_iff printedDenominator.ne').mpr
    rw [mul_comm]
    exact shearLaw
  refine ⟨printed, bulkLaw, ?_⟩
  rw [printed]
  constructor
  · intro equalModuli
    have shearPositive : 0 < shear := by
      rw [← printed]
      exact div_pos positiveYoung printedDenominator
    have same : 2 * (1 + poisson) * shear = 3 * (1 - 2 * poisson) * shear := by
      rw [shearLaw.symm, equalModuli]
      exact bulkLaw
    have equalDenominators := mul_right_cancel₀ shearPositive.ne' same
    linarith
  · intro value
    rw [value] at shearLaw bulkLaw
    linarith

end GeoLean.Statistics.XiaoLearningChecks

namespace GeoLean.Geophysics.ElasticWellLogs

export GeoLean.Statistics.XiaoLearningDerivations (dynamic_moduli_from_wave_balance)
export GeoLean.Statistics.XiaoLearningChecks (printed_bulk_formula_is_shear)

end GeoLean.Geophysics.ElasticWellLogs

namespace GeoLean.Geophysics.ElasticWellLogs

/-- If density is in g/cm³ and slowness in µs/ft, the shear modulus in
GPa needs a factor of 92903.04. Using µs/m instead changes the factor. -/
theorem shear_log_units (rho dt : ℚ) (positive : 0 < dt) :
    (1000*rho) / (dt * 0.000001 / 0.3048)^2 / 1000000000 =
      92903.04 * rho / dt^2 := by
  field_simp
  ring

/-- Positive Lamé bulk modulus is stricter than merely ordering the
slownesses. This tests whether the measured P and S pair can represent
a stable isotropic medium in the wave-balance formula. -/
theorem bulk_stable {rho p s : ℝ} (r : 0 < rho) (hp : 0 < p) (hs : 0 < s) :
    0 < rho / p^2 - 4*(rho/s^2)/3 ↔ 4*p^2 < 3*s^2 := by
  rw [sub_pos]
  field_simp

/-- The P/S pick ratio directly orders the reconstructed Poisson ratio
on the positive-denominator branch. -/
theorem poisson_ratio_order {a b : ℚ} (ha : 1 < a) (hb : 1 < b) :
    (a-2)/(2*(a-1)) ≤ (b-2)/(2*(b-1)) ↔ a ≤ b := by
  rw [div_le_div_iff₀ (by linarith : 0 < 2*(a-1)) (by linarith : 0 < 2*(b-1))]
  constructor <;> intro h <;> linarith

end GeoLean.Geophysics.ElasticWellLogs

namespace GeoLean.Geophysics.ElasticWellLogs.Inversion

alias dynamic_moduli_from_wave_balance :=
  GeoLean.Statistics.XiaoLearningDerivations.dynamic_moduli_from_wave_balance

alias printed_bulk_formula_is_shear :=
  GeoLean.Statistics.XiaoLearningChecks.printed_bulk_formula_is_shear

end GeoLean.Geophysics.ElasticWellLogs.Inversion
