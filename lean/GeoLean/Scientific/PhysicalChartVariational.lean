import GeoLean.Scientific.PhysicalChartReplay
import GeoLean.Scientific.VariationalTransport

/-! Variational transport on a chart and its physical image, for forms represented
by the corresponding diffusion integrals on the whole trial and test spaces. -/
namespace GeoLean.General.PhysicalChartSource

open GeoLean.FEM.Variational
open GeoLean.Scientific
open MeasureTheory

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Form representations are required for every pair of states in the two
problems. The physical representation uses the actual image of the region. -/
structure RectangleDiffusionForms {dimension : Nat}
    (sourceProblem : Problem V) (targetProblem : Problem W)
    (region : Set (Fin dimension → ℝ)) (chartMap : (Fin dimension → ℝ) → Fin dimension → ℝ) where
  referenceFields : V → V → PhysicalChart.DiffusionFields dimension
  physicalFields : W → W → PhysicalChart.DiffusionFields dimension
  referenceForm : ∀ u v, sourceProblem.form u v =
    ∫ point in region, (referenceFields u v).density point
  physicalForm : ∀ u v, targetProblem.form u v =
    ∫ point in chartMap '' region, (physicalFields u v).density point

private noncomputable def RectangleDiffusionForms.transport {dimension : Nat}
    {sourceProblem : Problem V} {targetProblem : Problem W}
    {region : Set (Fin dimension → ℝ)} {chartMap : (Fin dimension → ℝ) → Fin dimension → ℝ}
    (forms : RectangleDiffusionForms sourceProblem targetProblem region chartMap)
    (stateMap : V ≃L[ℝ] W)
    (load : ∀ v, targetProblem.load (stateMap v) = sourceProblem.load v)
    (weakForm : ∀ u v, (∫ point in region, (forms.referenceFields u v).density point) =
      ∫ point in chartMap '' region, (forms.physicalFields (stateMap u) (stateMap v)).density point) :
    VariationalTransport.Transport sourceProblem targetProblem where
  map := stateMap
  formScale := 1
  nonzero := one_ne_zero
  form u v := calc
    targetProblem.form (stateMap u) (stateMap v) = _ := forms.physicalForm _ _
    _ = (∫ point in region, (forms.referenceFields u v).density point) := (weakForm u v).symm
    _ = sourceProblem.form u v := (forms.referenceForm u v).symm
    _ = 1 * sourceProblem.form u v := (one_mul _).symm
  load v := by simpa only [one_mul] using load v

/-- Use the original two-axis chart to derive the all-state form identity.
The state map and load identity are supplied by the actual variational problems. -/
noncomputable def OriginalPhysicalChartCertificate.rectangle_variationalTransport
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChartCertificate bytes requestBytes limits bits sourceDigest chart request)
    (accepted : original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true)
    (axes : domain.frame.spatialDimension = 2)
    {sourceProblem : Problem V} {targetProblem : Problem W}
    (stateMap : V ≃L[ℝ] W)
    (forms : RectangleDiffusionForms sourceProblem targetProblem (rectangle.realRegion axes) chart.chart.realMapFin)
    {calibrated : RectangleCalibration 2}
    (fields : ∀ u v, CalibratedFields source domain references (rectangle.realRegion axes)
      chart.chart.realMapFin chart.chart.realPhysicalDiffusion chart.chart.realPhysicalCovector
      (forms.referenceFields u v) (forms.physicalFields (stateMap u) (stateMap v)) calibrated)
    (load : ∀ v, targetProblem.load (stateMap v) = sourceProblem.load v) :
    VariationalTransport.Transport sourceProblem targetProblem :=
  forms.transport stateMap load fun u v => (original.rectangle_weakForm accepted axes (fields u v)).2.2.2

/-- The corresponding all-state form identity for the original three-axis chart. -/
noncomputable def OriginalPhysicalChart3Certificate.rectangle_variationalTransport
    {bytes requestBytes limits bits sourceDigest chart request source requestedTarget domain rectangle references resolve}
    (original : OriginalPhysicalChart3Certificate bytes requestBytes limits bits sourceDigest chart request)
    (accepted : original.checkRectangle source requestedTarget (domain := domain) rectangle references resolve = true)
    (axes : domain.frame.spatialDimension = 3)
    {sourceProblem : Problem V} {targetProblem : Problem W}
    (stateMap : V ≃L[ℝ] W)
    (forms : RectangleDiffusionForms sourceProblem targetProblem (rectangle.realRegion axes) chart.chart.realMapFin)
    {calibrated : RectangleCalibration 3}
    (fields : ∀ u v, CalibratedFields source domain references (rectangle.realRegion axes)
      chart.chart.realMapFin chart.chart.realPhysicalDiffusion chart.chart.realPhysicalCovector
      (forms.referenceFields u v) (forms.physicalFields (stateMap u) (stateMap v)) calibrated)
    (load : ∀ v, targetProblem.load (stateMap v) = sourceProblem.load v) :
    VariationalTransport.Transport sourceProblem targetProblem :=
  forms.transport stateMap load fun u v => (original.rectangle_weakForm accepted axes (fields u v)).2.2.2

#print axioms OriginalPhysicalChartCertificate.rectangle_variationalTransport
#print axioms OriginalPhysicalChart3Certificate.rectangle_variationalTransport

end GeoLean.General.PhysicalChartSource
