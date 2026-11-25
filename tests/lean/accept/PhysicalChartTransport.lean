import GeoLean.Scientific.PhysicalChartReplay

namespace GeoLean.PhysicalChartTransportFixture
open GeoLean.General.PhysicalChart MeasureTheory
open GeoLean.General (BoundedAffinePhysicalChart CoordinateFrame Domain RectangularDomain SourceIndex)
open GeoLean.General.PhysicalChartSource GeoLean.General.ScientificTypeSource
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

private def frame : CoordinateFrame := ⟨⟨"reference-frame", 0⟩, "reference", 2⟩
private def domain : Domain := ⟨⟨"trial-domain", 0⟩, frame, "trial-region", .none⟩
private def rectangle : RectangularDomain frame := ⟨![0, 0], ![1, 2], by decide +kernel⟩

private def declaration : Declaration where
  identifier := "reflected-shear"
  domain := domain.identifier
  physicalFrame := "field-frame"
  measureSource := "trial-volume"
  gradientSource := "trial-gradient"
  operatorSource := "trial-operator"
  sourceVolume := 2
  matrix := chart.matrix
  translation := chart.translation
  sourceGradient := ⟨1, 0⟩
  sourceDiffusion := Matrix2.identity
  jacobian_nonzero := chart.jacobian_nonzero
  source_volume_nonnegative := by decide
  diffusion_symmetric := rfl

private def typedChart : BoundedAffinePhysicalChart domain :=
  ⟨⟨"original-chart", 0⟩, declaration, rfl⟩

theorem original_typed_restricted_image :
    let region := rectangle.realRegion (dimension := 2) rfl
    typedChart.declaration.domain = domain.identifier ∧
      Measure.map chart.realMapFin (volume.restrict region) =
        ENNReal.ofReal (1 / 2 : ℝ) • volume.restrict (chart.realMapFin '' region) := by
  obtain ⟨exactDomain, actualMeasure⟩ := typedChart.original_rectangle_pushforward rectangle rfl
  change Measure.map chart.realMapFin (volume.restrict (rectangle.realRegion (dimension := 2) rfl)) =
    ENNReal.ofReal |(chart.matrix.det : ℝ)⁻¹| •
      volume.restrict (chart.realMapFin '' rectangle.realRegion (dimension := 2) rfl) at actualMeasure
  rw [reflected_shear_exact.2] at actualMeasure
  norm_num at actualMeasure
  exact ⟨exactDomain, actualMeasure⟩

private def changedDomain : Domain := {domain with identifier := "foreign-trial"}

theorem foreign_domain_cannot_reuse_original_chart :
    ¬ ∃ admitted : BoundedAffinePhysicalChart changedDomain,
      admitted.declaration = declaration := by
  rintro ⟨admitted, same⟩
  have identity := admitted.domain_exact
  rw [same] at identity
  exact (by decide +kernel : declaration.domain ≠ changedDomain.identifier) identity

set_option maxRecDepth 12000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def limits : GeoLean.Wire.Limits := {bytes := 1024, depth := 16, nodes := 192}
private def chartBytes := bytes (include_str "../../fixtures/physical_chart_rectangles/chart2.json")
private def chartRequestBytes := bytes (include_str "../../fixtures/physical_chart_rectangles/chart2-request.json")
private def chartSource : SourceIndex :=
  ⟨"sha256:d3390a92810cea4112f2f54f282c98ef1d536ca7c1be80cfc86899aa0b64af93", chartBytes.length⟩
private def chartRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:b27dd8f99fa90f1635b9d6800733fc6db55b836e150992dfaaa48be792eaa5d3",
    "mathematical", [], chartSource.digest⟩
private def originalChart :
    OriginalPhysicalChartCertificate chartBytes chartRequestBytes limits 128 chartSource.digest declaration chartRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

private def references : ChartReferences :=
  ⟨⟨⟨"physical-frame", 0⟩, "physical-root", 2⟩, ⟨"measure-original", 0⟩, ⟨"gradient-original", 0⟩,
    ⟨"diffusion-original", 0⟩⟩
private def resolve : ResolveChartReference := fun role name =>
  if name = referenceNames declaration role then some (references.reference domain role) else none

theorem original_two_axis_rectangle_admitted :
    originalChart.checkRectangle chartSource chartRequest.target (domain := domain) rectangle references resolve = true := by
  decide +kernel

theorem original_two_axis_region_volumes :
    let region := rectangle.realRegion (dimension := 2) rfl
    volume region = 2 ∧ volume (declaration.chart.realMapFin '' region) = 4 := by
  have geometry := originalChart.rectangle_geometry original_two_axis_rectangle_admitted rfl
  refine ⟨?_, ?_⟩
  · simpa [declaration] using geometry.1
  · convert geometry.2.2 using 1
    norm_num [declaration, Declaration.chart, chart, Chart.physicalVolume, Chart.absoluteJacobian, Matrix2.det]

theorem original_two_axis_image_uses_exact_inverse :
    let region := rectangle.realRegion (dimension := 2) rfl
    declaration.chart.realMapFin '' region = declaration.chart.realInverseMapFin ⁻¹' region :=
  (originalChart.rectangle_inverse_image original_two_axis_rectangle_admitted rfl).2

private def frame3 : CoordinateFrame := ⟨⟨"reference-frame-three", 0⟩, "reference", 3⟩
private def domain3 : Domain := ⟨⟨"trial-domain-three", 0⟩, frame3, "trial-region-three", .none⟩
private def rectangle3 : RectangularDomain frame3 := ⟨![0, 0, 0], ![2, 1, 3], by decide +kernel⟩
private def declaration3 : Declaration3 :=
  ⟨"reflected-three-axis", domain3.identifier, "field-frame-three", "trial-volume", "trial-gradient",
    "trial-operator", 6, chart3.matrix, chart3.translation, ⟨1, 2, 3⟩, Matrix3.identity,
    chart3.jacobian_nonzero, by decide, rfl⟩
private def chart3Bytes := bytes (include_str "../../fixtures/physical_chart_rectangles/chart3.json")
private def chart3RequestBytes := bytes (include_str "../../fixtures/physical_chart_rectangles/chart3-request.json")
private def chart3Source : SourceIndex :=
  ⟨"sha256:801f436d081b4fd1fb769fbfcdb7c81b9ab808b199ea66cea9071f8ec5aa46d6", chart3Bytes.length⟩
private def chart3Request : ChartRequest :=
  ⟨"scientific-declaration", "sha256:3d1f7bd6b34961b4b790e7a1acd0dc40b05cd8ebbff4fb2658c0c6dfbb18cedd",
    "mathematical", [], chart3Source.digest⟩
private def originalThree :
    OriginalPhysicalChart3Certificate chart3Bytes chart3RequestBytes limits 128 chart3Source.digest declaration3 chart3Request :=
  ⟨by decide +kernel, by decide +kernel⟩
private def references3 : ChartReferences :=
  {references with physicalFrame := ⟨⟨"physical-frame-three", 0⟩, "physical-root", 3⟩}
private def resolve3 : ResolveChartReference := fun role name =>
  if name = referenceNames3 declaration3 role then some (references3.reference domain3 role) else none

theorem original_three_axis_rectangle_admitted :
    originalThree.checkRectangle chart3Source chart3Request.target (domain := domain3)
      rectangle3 references3 resolve3 = true := by
  decide +kernel

theorem original_three_axis_region_volumes :
    let region := rectangle3.realRegion (dimension := 3) rfl
    volume region = 6 ∧ volume (declaration3.chart.realMapFin '' region) = 36 := by
  have geometry := originalThree.rectangle_geometry original_three_axis_rectangle_admitted rfl
  refine ⟨?_, ?_⟩
  · simpa [declaration3] using geometry.1
  · convert geometry.2.2 using 1
    norm_num [declaration3, Declaration3.chart, chart3, Chart3.physicalVolume, Chart3.absoluteJacobian, Matrix3.det]

private def wrongChartBytes := bytes (include_str "../../fixtures/physical_chart_rectangles/wrong-volume.json")
private def wrongRequestBytes := bytes (include_str "../../fixtures/physical_chart_rectangles/wrong-volume-request.json")
private def wrongSource : SourceIndex :=
  ⟨"sha256:da0585b334e6efa3cfc96212b08a35b473d50d5c7c63a996782bf80d91886aee", wrongChartBytes.length⟩
private def wrongRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:593f5952076899d6ce5c3e3da6f7cca3ebf36491cce03d0fb60d2f6165495d71",
    "mathematical", [], wrongSource.digest⟩
private def wrongDeclaration : Declaration :=
  {declaration with sourceVolume := 3, source_volume_nonnegative := by decide}
private def originalWrong :
    OriginalPhysicalChartCertificate wrongChartBytes wrongRequestBytes limits 128 wrongSource.digest
      wrongDeclaration wrongRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem wrong_reported_source_volume_refused :
    originalWrong.checkRectangle wrongSource wrongRequest.target (domain := domain) rectangle references resolve = false := by
  decide +kernel

theorem foreign_operator_and_request_refused :
    originalChart.checkRectangle chartSource chartRequest.target (domain := domain) rectangle
        {references with diffusion := ⟨"unrelated-diffusion", 0⟩} resolve = false ∧
      originalChart.checkRectangle chartSource chart3Request.target (domain := domain) rectangle references resolve = false := by
  decide +kernel

private def region := rectangle.realRegion (dimension := 2) rfl
private def sourceMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  let matrix := declaration.sourceDiffusion
  !![(matrix.a : ℝ), (matrix.b : ℝ); (matrix.c : ℝ), (matrix.d : ℝ)]
private def originalCovector : Fin 2 → ℝ :=
  ![(declaration.sourceGradient.x : ℝ), (declaration.sourceGradient.y : ℝ)]
private def referenceFields : DiffusionFields 2 :=
  ⟨fun _ => sourceMatrix, fun _ => originalCovector, fun _ => originalCovector⟩
private noncomputable def physicalFields : DiffusionFields 2 :=
  ⟨fun _ => declaration.chart.realPhysicalDiffusion sourceMatrix,
    fun _ => declaration.chart.realPhysicalCovector originalCovector,
    fun _ => declaration.chart.realPhysicalCovector originalCovector⟩

private def fixtureCalibration : RectangleCalibration 2 := fun source support selected set map first second =>
  source = chartSource ∧ support = domain ∧ selected = references ∧ set = region ∧
    map = declaration.chart.realMapFin ∧ first = referenceFields ∧ second = physicalFields

private theorem calibratedFields :
    CalibratedFields chartSource domain references region declaration.chart.realMapFin
      declaration.chart.realPhysicalDiffusion declaration.chart.realPhysicalCovector
      referenceFields physicalFields fixtureCalibration := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  exact integrableOn_const (C := physicalFields.density ![0, 0])
    (by
      have exactVolume : volume (declaration.chart.realMapFin '' region) = 4 := original_two_axis_region_volumes.2
      rw [exactVolume]
      norm_num)

theorem calibrated_original_weak_form :
    IntegrableOn referenceFields.density region ∧
      (∫ point in region, referenceFields.density point) =
        ∫ point in declaration.chart.realMapFin '' region, physicalFields.density point :=
  (originalChart.rectangle_weakForm original_two_axis_rectangle_admitted rfl calibratedFields).2.2

theorem original_geometry_cannot_replace_missing_calibration :
    ¬ CalibratedFields chartSource domain references region declaration.chart.realMapFin
      declaration.chart.realPhysicalDiffusion declaration.chart.realPhysicalCovector
      referenceFields physicalFields (fun _ _ _ _ _ _ _ => False) :=
  fun rejected => rejected.independent

theorem two_axis_original_weak_form_has_value_two :
    (∫ point in declaration.chart.realMapFin '' region, physicalFields.density point) = 2 := by
  have exactMatrix : sourceMatrix = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sourceMatrix, declaration, Matrix2.identity, Matrix.one_apply]
  have density : referenceFields.density = fun _ => (1 : ℝ) := by
    funext point
    change dotProduct originalCovector (sourceMatrix.mulVec originalCovector) = 1
    rw [exactMatrix, Matrix.one_mulVec]
    norm_num [originalCovector, declaration, dotProduct, Fin.sum_univ_two]
  have realVolume : volume region = 2 := original_two_axis_region_volumes.1
  rw [← calibrated_original_weak_form.2, density, setIntegral_const, measureReal_def, realVolume]
  norm_num

private def region3 := rectangle3.realRegion (dimension := 3) rfl
private def sourceMatrix3 : Matrix (Fin 3) (Fin 3) ℝ :=
  let m := declaration3.sourceDiffusion
  !![(m.a : ℝ), (m.b : ℝ), (m.c : ℝ); (m.d : ℝ), (m.e : ℝ), (m.f : ℝ); (m.g : ℝ), (m.h : ℝ), (m.i : ℝ)]
private def originalCovector3 := declaration3.sourceGradient.realCoordinates
private def referenceFields3 : DiffusionFields 3 :=
  ⟨fun _ => sourceMatrix3, fun _ => originalCovector3, fun _ => originalCovector3⟩
private noncomputable def physicalFields3 : DiffusionFields 3 :=
  ⟨fun _ => declaration3.chart.realPhysicalDiffusion sourceMatrix3,
    fun _ => declaration3.chart.realPhysicalCovector originalCovector3,
    fun _ => declaration3.chart.realPhysicalCovector originalCovector3⟩
private def fixtureCalibration3 : RectangleCalibration 3 := fun source support selected set map first second =>
  source = chart3Source ∧ support = domain3 ∧ selected = references3 ∧ set = region3 ∧
    map = declaration3.chart.realMapFin ∧ first = referenceFields3 ∧ second = physicalFields3

private theorem calibratedFields3 :
    CalibratedFields chart3Source domain3 references3 region3 declaration3.chart.realMapFin
      declaration3.chart.realPhysicalDiffusion declaration3.chart.realPhysicalCovector
      referenceFields3 physicalFields3 fixtureCalibration3 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_⟩
  exact integrableOn_const (C := physicalFields3.density ![0, 0, 0])
    (by
      have exactVolume : volume (declaration3.chart.realMapFin '' region3) = 36 := original_three_axis_region_volumes.2
      rw [exactVolume]
      norm_num)

theorem three_axis_original_weak_form_has_value_eighty_four :
    (∫ point in declaration3.chart.realMapFin '' region3, physicalFields3.density point) = 84 := by
  have weakForm := (originalThree.rectangle_weakForm original_three_axis_rectangle_admitted rfl calibratedFields3).2.2.2
  have exactMatrix : sourceMatrix3 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [sourceMatrix3, declaration3, Matrix3.identity, Matrix.one_apply]
  have density : referenceFields3.density = fun _ => (14 : ℝ) := by
    funext point
    change dotProduct originalCovector3 (sourceMatrix3.mulVec originalCovector3) = 14
    rw [exactMatrix, Matrix.one_mulVec]
    norm_num [originalCovector3, declaration3, Vector3.realCoordinates, dotProduct, Fin.sum_univ_three]
    change (5 : ℝ) + 3 * 3 = 14
    norm_num
  have realVolume : volume region3 = 6 := original_three_axis_region_volumes.1
  have exactWeakForm : (∫ point in region3, referenceFields3.density point) =
      ∫ point in declaration3.chart.realMapFin '' region3, physicalFields3.density point := weakForm
  rw [← exactWeakForm, density, setIntegral_const, measureReal_def, realVolume]
  norm_num

#print axioms original_typed_restricted_image
#print axioms foreign_domain_cannot_reuse_original_chart
#print axioms reflected_three_axis_chart_exact
#print axioms original_three_axis_measure_factor
#print axioms changed_three_axis_measure_factor_refused
#print axioms actual_three_axis_field_derivative
#print axioms nonzero_original_three_axis_density
#print axioms reflected_shear_exact
#print axioms original_measure_factor
#print axioms changed_measure_factor_refused
#print axioms actual_field_derivative_on_original_chart
#print axioms original_two_axis_rectangle_admitted
#print axioms original_two_axis_region_volumes
#print axioms original_two_axis_image_uses_exact_inverse
#print axioms original_three_axis_rectangle_admitted
#print axioms original_three_axis_region_volumes
#print axioms wrong_reported_source_volume_refused
#print axioms foreign_operator_and_request_refused
#print axioms calibrated_original_weak_form
#print axioms original_geometry_cannot_replace_missing_calibration
#print axioms two_axis_original_weak_form_has_value_two
#print axioms three_axis_original_weak_form_has_value_eighty_four

end GeoLean.PhysicalChartTransportFixture
