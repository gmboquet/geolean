import GeoLean.Continuum.SteadyUniformChannelStress
import GeoLean.Geophysics.GrainShapeTransport
import GeoLean.Statistics.OriginLinearFit

/-!
# Stress and flux measurements in the Deal et al. narrow flume

EarthArXiv v1, physical p. 11, lines 406–440, DOI 10.1038/s41586-022-05564-6.
The authors use hydraulic radius to calculate a steady depth–slope stress
and compare it with a fit to measured velocity profiles. The momentum
balance yields a wetted-boundary average. Relating it to the bed stress
requires a wall traction or a separate observation. The Nature addendum
identifies the nominal width-to-depth ratio as approximately 0.1.
-/

namespace GeoLean.Geophysics.GrainShapeFlumeStress

open GeoLean.Continuum.SteadyUniformChannelStress
open GeoLean.Geophysics.GrainShapeTransport (depthSlopeStress)
open GeoLean.Statistics.OriginLinearFit

/-- Source p. 11, lines 428–435, for a uniform control volume with equal
end forces and momentum fluxes. The source slope factor is explicit. -/
theorem depth_slope_proxy_from_axial_balance
    (density gravity area wettedPerimeter length slopeFactor boundaryStress : ℝ)
    (hperimeter : 0 < wettedPerimeter) (hlength : 0 < length)
    (balance : 0 = density * gravity * area * length * slopeFactor -
      boundaryStress * (wettedPerimeter * length)) :
    boundaryStress = depthSlopeStress density gravity (hydraulicRadius area wettedPerimeter)
      slopeFactor :=
  uniform_stress_of_axial_balance density gravity area wettedPerimeter length
    slopeFactor boundaryStress hperimeter hlength balance

/-- Component error when the reported slope is a grade and is substituted
for the gravity projection. Wall partition is governed by a different premise. -/
theorem depth_slope_grade_error
    (density gravity radius grade : ℝ) (hscale : 0 ≤ density * gravity * radius)
    (hgrade : 0 ≤ grade) :
    0 ≤ depthSlopeStress density gravity radius grade -
        depthSlopeStress density gravity radius (downslopeFactor grade) ∧
    depthSlopeStress density gravity radius grade -
        depthSlopeStress density gravity radius (downslopeFactor grade) ≤
      density * gravity * radius * (grade ^ 3 / 2) := by
  obtain ⟨hlo, hhi⟩ := grade_approximation_error hgrade
  unfold depthSlopeStress
  rw [← mul_sub]
  exact ⟨mul_nonneg hscale hlo, mul_le_mul_of_nonneg_left hhi hscale⟩

/-- Source p. 11, lines 422–427. A captured solid inventory for a constant
per-width volume flux gives the source mass-to-volume conversion. -/
theorem trapped_flux_of_solid_inventory
    (grainDensity flumeWidth duration trappedMass perWidthVolumeFlux : ℝ)
    (hd : 0 < grainDensity) (hw : 0 < flumeWidth) (ht : 0 < duration)
    (capture : trappedMass = grainDensity * (perWidthVolumeFlux * flumeWidth * duration)) :
    perWidthVolumeFlux = trappedMass / (duration * flumeWidth * grainDensity) := by
  apply (eq_div_iff (mul_pos (mul_pos ht hw) hd).ne').2
  rw [capture]
  ring

/-- The nominal dimensions (1 cm wide, 10 cm water depth) are modeled by a
rectangular water section. The rounded radius in the source is about 0.5 cm. -/
theorem nominal_flume_geometry :
    (1 / 100 : ℝ) / (1 / 10) = 1 / 10 ∧
    hydraulicRadius ((1 / 100 : ℝ) * (1 / 10)) (1 / 100 + 2 * (1 / 10)) = 1 / 210 ∧
    (2 * (1 / 10 : ℝ)) / (1 / 100 + 2 * (1 / 10)) = 20 / 21 := by
  norm_num [hydraulicRadius]

/-- Two nonnegative bed and wall tractions can share a unit wetted-perimeter
mean at the source's nominal ratio. The tractions here are mathematical
witnesses normalized by mean stress, with no measured values substituted. -/
theorem nominal_flume_bed_traction_not_identified :
    let width : ℝ := 1 / 100
    let walls : ℝ := 2 * (1 / 10)
    ((width * 1 + walls * 1) / (width + walls) = 1) ∧
      ((width * (7 / 2) + walls * (7 / 8)) / (width + walls) = 1) ∧
      (1 : ℝ) ≠ 7 / 2 := by
  norm_num

/-- Extended Data Fig. 7 defines the fixed predictor in the Law of the
Wall fit. The selected elevations and velocities are those in the
paper's 20–80% window. -/
noncomputable def wallPredictor (diameter kappa elevation : ℝ) : ℝ :=
  Real.log (30 * elevation / diameter) / kappa

theorem wall_fit_unique {Sample : Type*} [Fintype Sample] (elevation velocity : Sample → ℝ)
    (diameter kappa proposedSpeed : ℝ)
    (henergy : 0 < predictorEnergy (fun i => wallPredictor diameter kappa (elevation i)))
    (hdistinct : proposedSpeed ≠
      coefficient (fun i => wallPredictor diameter kappa (elevation i)) velocity) :
    loss (fun i => wallPredictor diameter kappa (elevation i)) velocity
      (coefficient (fun i => wallPredictor diameter kappa (elevation i)) velocity) <
    loss (fun i => wallPredictor diameter kappa (elevation i)) velocity proposedSpeed :=
  strict_loss_increase _ _ _ henergy hdistinct

/-- Figure 7 right panel, visually picked marker ordinates and abscissae
from the embedded raster. Values use nominal pixel-to-stress scales. -/
private noncomputable def figureMeasured (i : Fin 8) : ℝ :=
  (![64, 87, 109, 134, 167, 187, 209, 229] : Fin 8 → ℝ) i / 1135

private noncomputable def figureProxy (i : Fin 8) : ℝ :=
  (![41, 52, 52, 57, 62, 79, 92, 117] : Fin 8 → ℝ) i / 1808

theorem figure_seven_raster_origin_fit :
    coefficient figureMeasured figureProxy = (51984135 : ℝ) / 181235728 := by
  norm_num [coefficient, predictorEnergy, figureMeasured, figureProxy, Fin.sum_univ_succ]

#print axioms depth_slope_proxy_from_axial_balance
#print axioms depth_slope_grade_error
#print axioms trapped_flux_of_solid_inventory
#print axioms nominal_flume_geometry
#print axioms nominal_flume_bed_traction_not_identified
#print axioms wall_fit_unique
#print axioms figure_seven_raster_origin_fit

end GeoLean.Geophysics.GrainShapeFlumeStress
