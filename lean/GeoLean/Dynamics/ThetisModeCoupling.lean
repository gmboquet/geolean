import GeoLean.Continuum.DepthAverage

/-!
# Thetis column mode coupling

Kärnä et al. (2018), physical PDF page 4 (printed page 4362), equations
(9) and (11)–(13). At a fixed horizontal coordinate the depth average is
taken over the wet column `[-h, η]`. The horizontal forcing computed from
the provisional deviation is constant in that column. Its time integral
removes exactly the vertical mean of the deviation.

The momentum recombination below is pointwise. The model's common advective
and viscous terms remain unsplit as in Eq. (11). No identification of the
discrete DG depth-average operator with this integral is assumed.
-/

namespace GeoLean.Dynamics.ThetisModeCoupling

open MeasureTheory Set GeoLean.Continuum.DepthAverage

abbrev HorizontalVelocity := EuclideanSpace ℝ (Fin 2)

/-- Equation (12). The units of the mean and timestep are m/s and s,
so the horizontal forcing has units m/s². -/
noncomputable def modeForcing (bathymetry elevation timestep : ℝ)
    (provisional : ℝ → HorizontalVelocity) : HorizontalVelocity :=
  timestep⁻¹ • mean (-bathymetry) elevation provisional

/-- Equation (13). Both velocity profiles have units m/s. -/
noncomputable def correctDeviation (timestep : ℝ) (forcing : HorizontalVelocity)
    (provisional : ℝ → HorizontalVelocity) : ℝ → HorizontalVelocity :=
  fun z => provisional z - timestep • forcing

/-- Equations (12)–(13) remove exactly the column integral of provisional
deviation, using the actual depth integral and the same column in both steps. -/
theorem corrected_deviation_integral_eq_zero
    {bathymetry elevation timestep : ℝ} (hwet : -bathymetry < elevation)
    (htimestep : 0 < timestep) {provisional : ℝ → HorizontalVelocity}
    (hprovisional : IntervalIntegrable provisional volume (-bathymetry) elevation) :
    (∫ z in -bathymetry..elevation,
      correctDeviation timestep (modeForcing bathymetry elevation timestep provisional)
        provisional z) = 0 := by
  simpa only [correctDeviation, modeForcing, smul_smul,
    mul_inv_cancel₀ htimestep.ne', one_smul] using
    (integral_sub_mean_eq_zero hwet hprovisional)

/-- If an approximate provisional velocity is used to compute Eq. (12),
its uniform velocity error bounds the mean left after applying Eq. (13)
to the reference provisional field. The timestep and update are exact. -/
theorem norm_corrected_mean_le_of_provisional_error
    {bathymetry elevation timestep error : ℝ} (hwet : -bathymetry < elevation)
    (htimestep : 0 < timestep) {provisional approxProvisional : ℝ → HorizontalVelocity}
    (hprovisional : IntervalIntegrable provisional volume (-bathymetry) elevation)
    (happrox : IntervalIntegrable approxProvisional volume (-bathymetry) elevation)
    (herror : ∀ z ∈ Ioc (-bathymetry) elevation,
      ‖approxProvisional z - provisional z‖ ≤ error) :
    ‖mean (-bathymetry) elevation (correctDeviation timestep
      (modeForcing bathymetry elevation timestep approxProvisional) provisional)‖ ≤ error := by
  unfold correctDeviation modeForcing
  simp only [smul_smul, mul_inv_cancel₀ htimestep.ne', one_smul]
  rw [mean_sub_const hwet hprovisional, norm_sub_rev]
  exact norm_mean_sub_mean_le hwet hprovisional happrox herror

/-- Adding the source's Eqs. (9) and (11) gives the unsplit Eq. (4).
The source's fixed-coefficient Coriolis action is linear in velocity,
and the time terms are related by differentiation of the velocity split. -/
theorem unsplit_momentum_of_coupled_modes
    (coriolis : HorizontalVelocity →ₗ[ℝ] HorizontalVelocity)
    (depthAverage deviation fullVelocity depthAverageRate deviationRate fullRate
      horizontalAdvection verticalAdvection freeSurfaceGradient internalPressureGradient
      horizontalViscosity verticalViscosity forcing : HorizontalVelocity)
    (hvelocity : fullVelocity = depthAverage + deviation)
    (hrate : fullRate = depthAverageRate + deviationRate)
    (hDepthAverageMomentum :
      depthAverageRate + coriolis depthAverage + freeSurfaceGradient = forcing)
    (hDeviationMomentum :
      deviationRate + horizontalAdvection + verticalAdvection + coriolis deviation +
        internalPressureGradient = horizontalViscosity + verticalViscosity - forcing) :
    fullRate + horizontalAdvection + verticalAdvection + coriolis fullVelocity +
      freeSurfaceGradient + internalPressureGradient =
        horizontalViscosity + verticalViscosity := by
  rw [hvelocity, hrate, map_add]
  calc
    _ = (depthAverageRate + coriolis depthAverage + freeSurfaceGradient) +
        (deviationRate + horizontalAdvection + verticalAdvection + coriolis deviation +
          internalPressureGradient) := by abel
    _ = _ := by rw [hDepthAverageMomentum, hDeviationMomentum, add_sub_cancel]

#print axioms corrected_deviation_integral_eq_zero
#print axioms norm_corrected_mean_le_of_provisional_error
#print axioms unsplit_momentum_of_coupled_modes

end GeoLean.Dynamics.ThetisModeCoupling
