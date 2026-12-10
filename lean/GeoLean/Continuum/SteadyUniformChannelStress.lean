import Mathlib

/-!
# Force balance in a prismatic open channel

The downstream gravity component and the average traction over the wetted
boundary appear in the axial control-volume momentum balance. Equal
section momentum fluxes and pressure forces yield the depth–slope formula
with hydraulic radius. Separate identities account for a grade substituted
for the downhill direction cosine and for a bed traction inferred from
a wetted-perimeter mean.
-/

namespace GeoLean.Continuum.SteadyUniformChannelStress

noncomputable def hydraulicRadius (area wettedPerimeter : ℝ) : ℝ := area / wettedPerimeter

/-- The slope factor is the component of the unit gravity direction along
the channel axis. The perimeter includes both the bed and the wet walls. -/
noncomputable def predictedBoundaryStress (density gravity area wettedPerimeter slopeFactor : ℝ) :
    ℝ :=
  density * gravity * hydraulicRadius area wettedPerimeter * slopeFactor

/-- Net end force and net outgoing momentum flux determine the exact
difference from the uniform-flow prediction. -/
theorem stress_residual_of_axial_balance
    (density gravity area wettedPerimeter length slopeFactor meanStress
      endForce netOutflowMomentum : ℝ)
    (hperimeter : 0 < wettedPerimeter) (hlength : 0 < length)
    (balance : netOutflowMomentum = endForce + density * gravity * area * length * slopeFactor -
      meanStress * (wettedPerimeter * length)) :
    meanStress - predictedBoundaryStress density gravity area wettedPerimeter slopeFactor =
      (endForce - netOutflowMomentum) / (wettedPerimeter * length) := by
  apply (eq_div_iff (mul_pos hperimeter hlength).ne').2
  unfold predictedBoundaryStress hydraulicRadius
  field_simp
  linear_combination balance

theorem uniform_stress_of_axial_balance
    (density gravity area wettedPerimeter length slopeFactor meanStress : ℝ)
    (hperimeter : 0 < wettedPerimeter) (hlength : 0 < length)
    (balance : 0 = density * gravity * area * length * slopeFactor -
      meanStress * (wettedPerimeter * length)) :
    meanStress = predictedBoundaryStress density gravity area wettedPerimeter slopeFactor := by
  apply sub_eq_zero.mp
  simpa using stress_residual_of_axial_balance density gravity area wettedPerimeter length
    slopeFactor meanStress 0 0 hperimeter hlength (by simpa using balance)

/-- The sine of the downhill angle obtained from the vertical change per
unit horizontal run. Nonnegative grades describe downstream decline. -/
noncomputable def downslopeFactor (grade : ℝ) : ℝ := grade / Real.sqrt (1 + grade ^ 2)

/-- The small-slope substitution incurs an absolute slope error bounded by
half the cube of the grade. This is purely a geometric bound. -/
theorem grade_approximation_error {grade : ℝ} (hg : 0 ≤ grade) :
    0 ≤ grade - downslopeFactor grade ∧ grade - downslopeFactor grade ≤ grade ^ 3 / 2 := by
  let rise := Real.sqrt (1 + grade ^ 2)
  have hsq : rise ^ 2 = 1 + grade ^ 2 := Real.sq_sqrt (by positivity)
  have hone : 1 ≤ rise := (Real.le_sqrt (by norm_num) (by positivity)).2 (by nlinarith)
  have hpos : 0 < rise := lt_of_lt_of_le (by norm_num) hone
  have hplus : 0 < rise + 1 := by linarith
  have hidentity : grade - downslopeFactor grade = grade ^ 3 / (rise * (rise + 1)) := by
    change grade - grade / rise = _
    field_simp
    nlinarith only [congrArg (fun q : ℝ => grade * q) hsq]
  rw [hidentity]
  refine ⟨div_nonneg (pow_nonneg hg _) (mul_pos hpos hplus).le, ?_⟩
  apply div_le_div_of_nonneg_left (pow_nonneg hg _) (by norm_num)
  calc
    (2 : ℝ) ≤ rise + 1 := by linarith
    _ ≤ rise * (rise + 1) := le_mul_of_one_le_left hplus.le hone

/-- For a section with distinct bed and wall tractions, the difference
between the actual bed traction and the mean is controlled by wetted
wall fraction and the bed-to-wall traction contrast. -/
theorem bed_stress_error_of_perimeter_mean
    (bedWidth wettedWallLength bedStress wallStress : ℝ)
    (hbed : 0 < bedWidth) (hwall : 0 ≤ wettedWallLength) :
    |bedStress - (bedWidth * bedStress + wettedWallLength * wallStress) /
      (bedWidth + wettedWallLength)| =
      (wettedWallLength / (bedWidth + wettedWallLength)) * |bedStress - wallStress| := by
  have hperimeter : 0 < bedWidth + wettedWallLength := add_pos_of_pos_of_nonneg hbed hwall
  have hcontrast :
      bedStress - (bedWidth * bedStress + wettedWallLength * wallStress) /
        (bedWidth + wettedWallLength) =
        (wettedWallLength / (bedWidth + wettedWallLength)) * (bedStress - wallStress) := by
    field_simp
    ring
  rw [hcontrast, abs_mul, abs_of_nonneg (div_nonneg hwall hperimeter.le)]

#print axioms stress_residual_of_axial_balance
#print axioms uniform_stress_of_axial_balance
#print axioms grade_approximation_error
#print axioms bed_stress_error_of_perimeter_mean

end GeoLean.Continuum.SteadyUniformChannelStress
