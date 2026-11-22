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

#print axioms reflected_shear_exact
#print axioms original_measure_factor
#print axioms changed_measure_factor_refused
#print axioms actual_field_derivative_on_original_chart

end GeoLean.PhysicalChartTransportFixture
