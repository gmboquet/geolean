import GeoLean.General.PhysicalChartSource
import GeoLean.General.ScientificTypes

/-! Check original affine charts against a selected rectangle and its physical references. -/
namespace GeoLean.General.PhysicalChartSource

open GeoLean.General.ScientificTypeSource MeasureTheory
open scoped BigOperators

inductive ChartReferenceRole where
  | domain | physicalFrame | measure | gradient | diffusion
  deriving DecidableEq

structure ChartReferences where
  physicalFrame : CoordinateFrame
  measure : SourceIndex
  gradient : SourceIndex
  diffusion : SourceIndex

def ChartReferences.reference (references : ChartReferences) (domain : Domain) : ChartReferenceRole → SourceIndex
  | .domain => domain.source
  | .physicalFrame => references.physicalFrame.source
  | .measure => references.measure
  | .gradient => references.gradient
  | .diffusion => references.diffusion

abbrev ResolveChartReference := ChartReferenceRole → String → Option SourceIndex

def referenceNames (chart : PhysicalChart.Declaration) : ChartReferenceRole → String
  | .domain => chart.domain
  | .physicalFrame => chart.physicalFrame
  | .measure => chart.measureSource
  | .gradient => chart.gradientSource
  | .diffusion => chart.operatorSource

def referenceNames3 (chart : PhysicalChart.Declaration3) : ChartReferenceRole → String
  | .domain => chart.domain
  | .physicalFrame => chart.physicalFrame
  | .measure => chart.measureSource
  | .gradient => chart.gradientSource
  | .diffusion => chart.operatorSource

def rectangleVolume {frame : CoordinateFrame} (rectangle : RectangularDomain frame) : ℚ :=
  ∏ axis : Fin frame.spatialDimension, (rectangle.upper axis - rectangle.lower axis)

theorem volume_realRegion {frame : CoordinateFrame} (rectangle : RectangularDomain frame)
    {dimension : Nat} (axes : frame.spatialDimension = dimension) :
    volume (rectangle.realRegion axes) = ENNReal.ofReal (rectangleVolume rectangle : ℝ) := by
  subst dimension
  change volume rectangle.realMembership = _
  rw [rectangle.volume_realMembership, rectangleVolume, Rat.cast_prod]
  simp_rw [Rat.cast_sub]
  exact (ENNReal.ofReal_prod_of_nonneg fun axis _ => sub_nonneg.mpr
    (Rat.cast_le.mpr (rectangle.ordered axis))).symm

private def chartRoles : List ChartReferenceRole := [.domain, .physicalFrame, .measure, .gradient, .diffusion]

def RectangleMatches (dimension : Nat) (names : ChartReferenceRole → String) (reportedVolume : ℚ)
    (sourceDigest : String) (byteCount : Nat) (request : ChartRequest) (source : SourceIndex)
    (requestedTarget : String) {domain : Domain} (rectangle : RectangularDomain domain.frame)
    (references : ChartReferences) (resolve : ResolveChartReference) : Prop :=
  source.digest = sourceDigest ∧ source.bytes = byteCount ∧
  request.rootKind = "scientific-declaration" ∧ request.target = requestedTarget ∧
  names .domain = domain.identifier ∧
  domain.frame.spatialDimension = dimension ∧ references.physicalFrame.spatialDimension = dimension ∧
  reportedVolume = rectangleVolume rectangle ∧
  chartRoles.all (fun role => decide (resolve role (names role) = some (references.reference domain role))) = true

private instance {domain : Domain} (dimension : Nat) (names : ChartReferenceRole → String) (reportedVolume : ℚ)
    (sourceDigest : String) (byteCount : Nat) (request : ChartRequest) (source : SourceIndex)
    (requestedTarget : String) (rectangle : RectangularDomain domain.frame)
    (references : ChartReferences) (resolve : ResolveChartReference) :
    Decidable (RectangleMatches dimension names reportedVolume sourceDigest byteCount request source
      requestedTarget rectangle references resolve) := by
  unfold RectangleMatches
  infer_instance

/-- The caller supplies measured original-byte and denotation identities and the
role-specific resolution of the named originals. -/
def OriginalPhysicalChartCertificate.checkRectangle
    {bytes requestBytes limits bits sourceDigest chart request}
    (_original : OriginalPhysicalChartCertificate bytes requestBytes limits bits sourceDigest chart request)
    (source : SourceIndex) (requestedTarget : String) {domain : Domain}
    (rectangle : RectangularDomain domain.frame) (references : ChartReferences)
    (resolve : ResolveChartReference) : Bool :=
  decide (RectangleMatches 2 (referenceNames chart) chart.sourceVolume sourceDigest bytes.length
    request source requestedTarget rectangle references resolve)

def OriginalPhysicalChart3Certificate.checkRectangle
    {bytes requestBytes limits bits sourceDigest chart request}
    (_original : OriginalPhysicalChart3Certificate bytes requestBytes limits bits sourceDigest chart request)
    (source : SourceIndex) (requestedTarget : String) {domain : Domain}
    (rectangle : RectangularDomain domain.frame) (references : ChartReferences)
    (resolve : ResolveChartReference) : Bool :=
  decide (RectangleMatches 3 (referenceNames3 chart) chart.sourceVolume sourceDigest bytes.length
    request source requestedTarget rectangle references resolve)

theorem OriginalPhysicalChartCertificate.checkRectangle_exact
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChartCertificate bytes requestBytes limits bits sourceDigest chart request) :
    original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true ↔
      RectangleMatches 2 (referenceNames chart) chart.sourceVolume sourceDigest bytes.length request source
        requestedTarget rectangle references resolve := by
  simp [OriginalPhysicalChartCertificate.checkRectangle]

theorem OriginalPhysicalChart3Certificate.checkRectangle_exact
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChart3Certificate bytes requestBytes limits bits sourceDigest chart request) :
    original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true ↔
      RectangleMatches 3 (referenceNames3 chart) chart.sourceVolume sourceDigest bytes.length request source
        requestedTarget rectangle references resolve := by
  simp [OriginalPhysicalChart3Certificate.checkRectangle]

theorem RectangleMatches.references_exact
    {dimension names reportedVolume sourceDigest byteCount request source requestedTarget domain rectangle references resolve}
    (matched : RectangleMatches dimension names reportedVolume sourceDigest byteCount request source
      requestedTarget (domain := domain) rectangle references resolve) (role : ChartReferenceRole) :
    resolve role (names role) = some (references.reference domain role) := by
  obtain ⟨_, _, _, _, _, _, _, _, checked⟩ := matched
  have member : role ∈ chartRoles := by cases role <;> simp [chartRoles]
  exact of_decide_eq_true (List.all_eq_true.mp checked role member)

private theorem image_volume {dimension : Nat} {map : (Fin dimension → ℝ) → Fin dimension → ℝ}
    {region : Set (Fin dimension → ℝ)} {determinant sourceVolume : ℝ}
    (measurable : Measurable map) (nonzero : determinant ≠ 0)
    (source : volume region = ENNReal.ofReal sourceVolume)
    (pushforward : Measure.map map (volume.restrict region) =
      ENNReal.ofReal |determinant⁻¹| • volume.restrict (map '' region)) :
    volume (map '' region) = ENNReal.ofReal (|determinant| * sourceVolume) := by
  have factor : 0 < |determinant| := abs_pos.mpr nonzero
  have scaled := congrArg (fun (measure : Measure (Fin dimension → ℝ)) => measure Set.univ) pushforward
  simp only [Measure.map_apply measurable MeasurableSet.univ, Set.preimage_univ,
    Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul] at scaled
  rw [source, abs_inv, ENNReal.ofReal_inv_of_pos factor] at scaled
  have nonzeroFactor : ENNReal.ofReal |determinant| ≠ 0 := by simpa using nonzero
  calc
    volume (map '' region) =
        (ENNReal.ofReal |determinant| * (ENNReal.ofReal |determinant|)⁻¹) * volume (map '' region) := by
      rw [ENNReal.mul_inv_cancel nonzeroFactor ENNReal.ofReal_ne_top, one_mul]
    _ = ENNReal.ofReal (|determinant| * sourceVolume) := by
      rw [mul_assoc, ← scaled, ENNReal.ofReal_mul factor.le]

theorem OriginalPhysicalChartCertificate.rectangle_geometry
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChartCertificate bytes requestBytes limits bits sourceDigest chart request)
    (accepted : original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true)
    (axes : domain.frame.spatialDimension = 2) :
    let region := rectangle.realRegion axes
    let actual := chart.chart
    volume region = ENNReal.ofReal (chart.sourceVolume : ℝ) ∧
      Measure.map actual.realMapFin (volume.restrict region) =
        ENNReal.ofReal |(actual.matrix.det : ℝ)⁻¹| • volume.restrict (actual.realMapFin '' region) ∧
      volume (actual.realMapFin '' region) = ENNReal.ofReal (actual.physicalVolume chart.sourceVolume : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, exactVolume, _⟩ := original.checkRectangle_exact.mp accepted
  have sourceVolume := (volume_realRegion rectangle axes).trans
    (congrArg (fun q : ℚ => ENNReal.ofReal (q : ℝ)) exactVolume.symm)
  have mapped := chart.chart.map_restrict_volume_fin (rectangle.realRegion axes)
  have nonzero : (chart.chart.matrix.det : ℝ) ≠ 0 := by exact_mod_cast chart.jacobian_nonzero
  refine ⟨sourceVolume, mapped, ?_⟩
  simpa only [PhysicalChart.Chart.physicalVolume, PhysicalChart.Chart.absoluteJacobian, Rat.cast_mul, Rat.cast_abs]
    using image_volume chart.chart.continuous_realMapFin.measurable nonzero sourceVolume mapped

/-- The admitted image is the set of physical points whose original inverse
coordinates lie in the selected source region. -/
theorem OriginalPhysicalChartCertificate.rectangle_inverse_image
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChartCertificate bytes requestBytes limits bits sourceDigest chart request)
    (accepted : original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true)
    (axes : domain.frame.spatialDimension = 2) :
    let region := rectangle.realRegion axes
    let actual := chart.chart
    (∀ role, resolve role (referenceNames chart role) = some (references.reference domain role)) ∧
      actual.realMapFin '' region = actual.realInverseMapFin ⁻¹' region := by
  refine ⟨(original.checkRectangle_exact.mp accepted).references_exact, ?_⟩
  ext point
  constructor
  · rintro ⟨referencePoint, inside, rfl⟩
    change chart.chart.realInverseMapFin (chart.chart.realMapFin referencePoint) ∈ rectangle.realRegion axes
    simpa only [chart.chart.realInverseMapFin_map] using inside
  · intro inside
    exact ⟨chart.chart.realInverseMapFin point, inside, chart.chart.realMapFin_inverse point⟩

theorem OriginalPhysicalChart3Certificate.rectangle_geometry
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChart3Certificate bytes requestBytes limits bits sourceDigest chart request)
    (accepted : original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true)
    (axes : domain.frame.spatialDimension = 3) :
    let region := rectangle.realRegion axes
    let actual := chart.chart
    volume region = ENNReal.ofReal (chart.sourceVolume : ℝ) ∧
      Measure.map actual.realMapFin (volume.restrict region) =
        ENNReal.ofReal |(actual.matrix.det : ℝ)⁻¹| • volume.restrict (actual.realMapFin '' region) ∧
      volume (actual.realMapFin '' region) = ENNReal.ofReal (actual.physicalVolume chart.sourceVolume : ℝ) := by
  obtain ⟨_, _, _, _, _, _, _, exactVolume, _⟩ := original.checkRectangle_exact.mp accepted
  have sourceVolume := (volume_realRegion rectangle axes).trans
    (congrArg (fun q : ℚ => ENNReal.ofReal (q : ℝ)) exactVolume.symm)
  have mapped := chart.chart.map_restrict_volume_fin (rectangle.realRegion axes)
  have nonzero : (chart.chart.matrix.det : ℝ) ≠ 0 := by exact_mod_cast chart.jacobian_nonzero
  refine ⟨sourceVolume, mapped, ?_⟩
  simpa only [PhysicalChart.Chart3.physicalVolume, PhysicalChart.Chart3.absoluteJacobian, Rat.cast_mul, Rat.cast_abs]
    using image_volume chart.chart.continuous_realMapFin.measurable nonzero sourceVolume mapped

/-- An independent calibration selects the exact original chart, typed region,
source references, coordinate map, and the actual pair of field realizations. -/
abbrev RectangleCalibration (dimension : Nat) :=
  SourceIndex → Domain → ChartReferences → Set (Fin dimension → ℝ) →
    ((Fin dimension → ℝ) → Fin dimension → ℝ) →
    PhysicalChart.DiffusionFields dimension → PhysicalChart.DiffusionFields dimension → Prop

structure CalibratedFields {dimension : Nat} (source : SourceIndex) (domain : Domain)
    (references : ChartReferences) (region : Set (Fin dimension → ℝ))
    (map : (Fin dimension → ℝ) → Fin dimension → ℝ)
    (operatorMap : Matrix (Fin dimension) (Fin dimension) ℝ → Matrix (Fin dimension) (Fin dimension) ℝ)
    (covectorMap : (Fin dimension → ℝ) → Fin dimension → ℝ)
    (reference physical : PhysicalChart.DiffusionFields dimension)
    (calibrated : RectangleCalibration dimension) : Prop where
  independent : calibrated source domain references region map reference physical
  operator : ∀ point ∈ region, physical.operator (map point) = operatorMap (reference.operator point)
  left : ∀ point ∈ region, physical.left (map point) = covectorMap (reference.left point)
  right : ∀ point ∈ region, physical.right (map point) = covectorMap (reference.right point)
  integrable : IntegrableOn physical.density (map '' region)

theorem OriginalPhysicalChartCertificate.rectangle_weakForm
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChartCertificate bytes requestBytes limits bits sourceDigest chart request)
    (accepted : original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true)
    (axes : domain.frame.spatialDimension = 2) {reference physical : PhysicalChart.DiffusionFields 2}
    {calibrated : RectangleCalibration 2}
    (fields : CalibratedFields source domain references (rectangle.realRegion axes) chart.chart.realMapFin
      chart.chart.realPhysicalDiffusion chart.chart.realPhysicalCovector reference physical calibrated) :
    let region := rectangle.realRegion axes
    let map := chart.chart.realMapFin
    (∀ role, resolve role (referenceNames chart role) = some (references.reference domain role)) ∧
      calibrated source domain references region map reference physical ∧
      IntegrableOn reference.density region ∧
      (∫ point in region, reference.density point) = ∫ point in map '' region, physical.density point :=
  ⟨(original.checkRectangle_exact.mp accepted).references_exact, fields.independent,
    chart.chart.integral_diffusion_density_on _ (rectangle.realRegion_measurable axes)
      reference physical fields.operator fields.left fields.right fields.integrable⟩

theorem OriginalPhysicalChart3Certificate.rectangle_weakForm
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChart3Certificate bytes requestBytes limits bits sourceDigest chart request)
    (accepted : original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true)
    (axes : domain.frame.spatialDimension = 3) {reference physical : PhysicalChart.DiffusionFields 3}
    {calibrated : RectangleCalibration 3}
    (fields : CalibratedFields source domain references (rectangle.realRegion axes) chart.chart.realMapFin
      chart.chart.realPhysicalDiffusion chart.chart.realPhysicalCovector reference physical calibrated) :
    let region := rectangle.realRegion axes
    let map := chart.chart.realMapFin
    (∀ role, resolve role (referenceNames3 chart role) = some (references.reference domain role)) ∧
      calibrated source domain references region map reference physical ∧
      IntegrableOn reference.density region ∧
      (∫ point in region, reference.density point) = ∫ point in map '' region, physical.density point :=
  ⟨(original.checkRectangle_exact.mp accepted).references_exact, fields.independent,
    chart.chart.integral_diffusion_density_on _ (rectangle.realRegion_measurable axes)
      reference physical fields.operator fields.left fields.right fields.integrable⟩

#print axioms volume_realRegion
#print axioms OriginalPhysicalChartCertificate.checkRectangle_exact
#print axioms OriginalPhysicalChart3Certificate.checkRectangle_exact
#print axioms RectangleMatches.references_exact
#print axioms OriginalPhysicalChartCertificate.rectangle_geometry
#print axioms OriginalPhysicalChartCertificate.rectangle_inverse_image
#print axioms OriginalPhysicalChart3Certificate.rectangle_geometry
#print axioms OriginalPhysicalChartCertificate.rectangle_weakForm
#print axioms OriginalPhysicalChart3Certificate.rectangle_weakForm

end GeoLean.General.PhysicalChartSource
