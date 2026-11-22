import GeoLean.General.PhysicalChart

namespace GeoLean.PhysicalChartTransportFixture
open GeoLean.General.PhysicalChart MeasureTheory
open scoped Matrix

private def chart : Chart := ⟨⟨2, 1, 0, -1⟩, ⟨3, 5⟩, by norm_num [Matrix2.det]⟩

theorem reflected_shear_exact :
    chart.realMapFin ![1, 2] = ![7, 3] ∧ chart.matrix.det = -2 := by
  constructor
  · funext coordinate
    fin_cases coordinate <;>
      norm_num [chart, Chart.realMapFin, Chart.realMatrix, Chart.realTranslation, dotProduct,
        Fin.sum_univ_two]
  · decide +kernel

theorem original_measure_factor :
    Measure.map chart.realMapFin (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal (1 / 2 : ℝ) • volume := by
  rw [chart.map_volume_fin, reflected_shear_exact.2]
  norm_num

theorem changed_measure_factor_refused : |(chart.matrix.det : ℝ)⁻¹| ≠ (2 : ℝ) := by
  rw [reflected_shear_exact.2]
  norm_num

private def referenceCovector : Fin 2 → ℝ := ![2, 0]

private noncomputable def physicalField : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  covectorForm (chart.realPhysicalCovector referenceCovector)

theorem actual_field_derivative_on_original_chart :
    HasFDerivAt (physicalField ∘ chart.realMapFin) (covectorForm referenceCovector) ![1, 2] :=
  chart.hasFDerivAt_covector_pullback ![1, 2] physicalField referenceCovector
    physicalField.hasFDerivAt

private def chart3 : Chart3 :=
  ⟨⟨-1, 0, 0, 0, 2, 0, 0, 0, 3⟩, ⟨1, 0, 4⟩, by norm_num [Matrix3.det]⟩

theorem reflected_three_axis_chart_exact :
    chart3.realMapFin ![2, 1, 3] = ![-1, 2, 13] ∧ chart3.matrix.det = -6 := by
  constructor
  · funext coordinate
    fin_cases coordinate <;>
      norm_num [chart3, Chart3.realMapFin, Chart3.realMatrix, Vector3.realCoordinates]
  · norm_num [chart3, Matrix3.det]

theorem original_three_axis_measure_factor :
    Measure.map chart3.realMapFin (volume : Measure (Fin 3 → ℝ)) =
      ENNReal.ofReal (1 / 6 : ℝ) • volume := by
  rw [chart3.map_volume_fin, reflected_three_axis_chart_exact.2]
  norm_num

theorem changed_three_axis_measure_factor_refused :
    |(chart3.matrix.det : ℝ)⁻¹| ≠ (1 / 3 : ℝ) := by
  rw [reflected_three_axis_chart_exact.2]
  norm_num

private def derivative3 : Fin 3 → ℝ := ![1, 2, 3]

private noncomputable def physicalField3 : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  covectorForm (chart3.realPhysicalCovector derivative3)

theorem actual_three_axis_field_derivative :
    HasFDerivAt (physicalField3 ∘ chart3.realMapFin) (covectorForm derivative3) ![2, 1, 3] :=
  chart3.hasFDerivAt_covector_pullback ![2, 1, 3] physicalField3 derivative3
    physicalField3.hasFDerivAt

theorem nonzero_original_three_axis_density :
    |(chart3.matrix.det : ℝ)| * dotProduct (chart3.realPhysicalCovector derivative3)
      ((chart3.realPhysicalDiffusion 1).mulVec (chart3.realPhysicalCovector derivative3)) = 14 := by
  rw [chart3.real_diffusion_density, Matrix.one_mulVec]
  norm_num [derivative3, dotProduct, Fin.sum_univ_three]
  change (5 : ℝ) + 3 * 3 = 14
  norm_num

#print axioms reflected_three_axis_chart_exact
#print axioms original_three_axis_measure_factor
#print axioms changed_three_axis_measure_factor_refused
#print axioms actual_three_axis_field_derivative
#print axioms nonzero_original_three_axis_density
#print axioms reflected_shear_exact
#print axioms original_measure_factor
#print axioms changed_measure_factor_refused
#print axioms actual_field_derivative_on_original_chart

end GeoLean.PhysicalChartTransportFixture
