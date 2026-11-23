import GeoLean.Validation.CoDatumFloodProjection

/-! Compose the original measured forecast and co-datum survey into a
scoped comparison report with exact depth, area, covariance and custody. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource (Declaration)
open SharedBiasOriginals (Document)
open SharedSystematicConsistency (Band realBand)
open RegisteredAllowanceCriteria (Decision)
open MeasureTheory
open scoped BigOperators

def projectedExtent (patches : List PatchProjection) (threshold : ℚ) : Band :=
  extentBand (fun i : Fin patches.length => (patches.get i).depth)
    (fun i => (patches.get i).patch.area) threshold

def projectedMean (patches : List PatchProjection) : DepthRange :=
  cellMean (fun i : Fin patches.length => (patches.get i).depth) (fun i => (patches.get i).patch.area)

theorem projected_extent_sound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (rows : List PatchProjection) (supports : Fin rows.length → Set Ω) (domain : Set Ω)
    (cover : PatchCover μ supports domain (fun i => (rows.get i).patch.area))
    (actual : Ω → ℝ) (measurable : Measurable actual) (threshold : ℚ)
    (bounds : ∀ i point, point ∈ supports i → (rows.get i).depth.Contains (actual point)) :
    μ.real (wetSupport domain actual threshold) ∈ realBand (projectedExtent rows threshold) :=
  cover.extent_sound (fun i => (rows.get i).depth) actual measurable threshold bounds

theorem projected_mean_sound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (rows : List PatchProjection) (supports : Fin rows.length → Set Ω) (cell : Set Ω)
    (cover : PatchCover μ supports cell (fun i => (rows.get i).patch.area))
    (actual : Ω → ℝ) (integrable : ∀ i, IntegrableOn actual (supports i) μ)
    (positive : 0 < ∑ i : Fin rows.length, (rows.get i).patch.area)
    (bounds : ∀ i point, point ∈ supports i → (rows.get i).depth.Contains (actual point)) :
    (projectedMean rows).Contains ((∫ point in cell, actual point ∂μ) / μ.real cell) :=
  cover.cell_mean_sound (fun i => (rows.get i).depth) actual integrable positive bounds

structure Comparison where
  prediction : Band
  observed : DepthRange
  tolerance : ℚ

def Comparison.error (comparison : Comparison) : DepthRange :=
  discrepancyRange comparison.prediction comparison.observed

def Comparison.decision (comparison : Comparison) : Decision :=
  comparison.error.decision comparison.tolerance

theorem Comparison.rejection_sound (comparison : Comparison) {prediction observed : ℝ}
    (model : prediction ∈ realBand comparison.prediction) (field : comparison.observed.Contains observed)
    (adverse : comparison.decision = .rejected) : (comparison.tolerance : ℝ) < |observed - prediction| :=
  comparison.error.rejection_sound comparison.tolerance (discrepancy_sound _ _ model field) adverse

theorem Comparison.within_sound (comparison : Comparison) {prediction observed : ℝ}
    (model : prediction ∈ realBand comparison.prediction) (field : comparison.observed.Contains observed)
    (within : comparison.decision = .within) : |observed - prediction| ≤ (comparison.tolerance : ℝ) :=
  comparison.error.within_sound comparison.tolerance (discrepancy_sound _ _ model field) within

private def compareCell (planned : List Cell) (produced : List PredictedDepth) (rows : List PatchProjection)
    (criterion : DepthCriterion) : Option (String × Comparison) := do
  let cell ← planned.find? (fun cell => cell.name == criterion.cell)
  let prediction ← produced.find? (fun prediction => prediction.cell == criterion.cell)
  let patches ← cell.patches.mapM (fun patch => rows.find? (fun row => decide (row.patch.support = patch.support)))
  return (cell.name, ⟨prediction.band, projectedMean patches, criterion.tolerance⟩)

structure SurveyReport where
  scope : SurveyScope
  plan : SourceIndex
  run : SourceIndex
  produced : SourceIndex
  release : SourceIndex
  method : SourceIndex
  depth : List (String × Comparison)
  extent : Comparison
  familyRisk : Option GeoLean.Statistics.DependentRiskSource.Report

structure ReplayedSurvey {originals limits} (prepared : PreparedSurvey originals limits) where
  patches : ProjectedPatches prepared.plan.decoded.val.patches
  report : SurveyReport

inductive ReplayFailure
  | projection (code : ProjectionFailure)
  | criterionMismatch
  deriving DecidableEq, Repr

def replaySurvey {originals limits} (prepared : PreparedSurvey originals limits) (bodies : List Document) :
    Except ReplayFailure (ReplayedSurvey prepared) := do
  let patches ← (projectSurvey prepared bodies).mapError .projection
  let chosen := originals.planSelection
  let method := prepared.method.decoded.val
  let prediction := prepared.prediction.decoded.val
  let some depth := method.depth.mapM (compareCell prepared.plan.decoded.val.cells prediction.depth patches.rows)
    | throw .criterionMismatch
  let extent := projectedExtent patches.rows chosen.scope.wetDepth
  let report : SurveyReport :=
    ⟨chosen.scope, chosen.original, originals.runSelection.original, originals.runSelection.identity.output,
      originals.releaseSelection.original, chosen.method, depth,
      ⟨prediction.extent, ⟨extent.1, some extent.2⟩, method.extentTolerance⟩,
      method.risk.map Declaration.report⟩
  return ⟨patches, report⟩

#print axioms projected_extent_sound
#print axioms projected_mean_sound
#print axioms Comparison.rejection_sound
#print axioms Comparison.within_sound

end GeoLean.Validation.CoDatumFloodObservation
