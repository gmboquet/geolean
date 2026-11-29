import GeoLean.RiverFormation.R01.InitiationOriginals
import GeoLean.RiverFormation.R01.InitiationTrigger
import Mathlib.Algebra.BigOperators.Fin

/-! Soundness of the checked rational segment values for real runoff and work.
The original terrain, slope and runoff envelopes remain premises of the field model. -/

namespace GeoLean.RiverFormation.R01.InitiationOriginals

open GeoLean.RiverFormation.R01.InitiationTrigger
open MeasureTheory Set
open scoped BigOperators

noncomputable section

private theorem cast_sumCells {count : ℕ} (term : Fin count → ℚ) :
    (↑(sumCells term) : ℝ) = ∑ cell, (term cell : ℝ) := by
  simp [sumCells, List.sum_ofFn, Rat.cast_sum]

def Band.Encloses (band : Band) (value : ℝ) : Prop :=
  (band.lower : ℝ) ≤ value ∧ value ≤ (band.upper : ℝ)

def CheckedChart.real {chart : Chart} (checked : CheckedChart chart) : Drainage chart.cells.length where
  weight source target := (chart.weight source target : ℝ)
  nonnegative source target := by exact_mod_cast checked.nonnegative source target
  later source target ordered := by simp [checked.later source target ordered]
  rowBound source := by
    rw [← cast_sumCells]
    exact_mod_cast checked.rowBound source

variable {chart : Chart} {segment : Segment}

theorem CheckedSegment.lowerRoutes (flow : CheckedSegment chart segment) (network : CheckedChart chart) :
    network.real.Routes (fun node => ((segment.supplied chart node).lower : ℝ))
      (fun node => ((flow.discharge node).lower : ℝ)) := by
  intro node
  have balance := congrArg (fun value : ℚ => (value : ℝ)) (flow.lowerBalance node)
  simpa only [CheckedChart.real, Rat.cast_add, cast_sumCells, Rat.cast_mul] using balance

theorem CheckedSegment.upperRoutes (flow : CheckedSegment chart segment) (network : CheckedChart chart) :
    network.real.Routes (fun node => ((segment.supplied chart node).upper : ℝ))
      (fun node => ((flow.discharge node).upper : ℝ)) := by
  intro node
  have balance := congrArg (fun value : ℚ => (value : ℝ)) (flow.upperBalance node)
  simpa only [CheckedChart.real, Rat.cast_add, cast_sumCells, Rat.cast_mul] using balance

theorem CheckedSegment.lowerDischargeNonnegative (flow : CheckedSegment chart segment)
    (network : CheckedChart chart) (node : Fin chart.cells.length) : 0 ≤ ((flow.discharge node).lower : ℝ) := by
  have zeroRoutes : network.real.Routes (fun _ => 0) (fun _ => 0) := by
    intro cell
    simp
  have sourceNonnegative : ∀ cell, (0 : ℝ) ≤ ((segment.supplied chart cell).lower : ℝ) := by
    intro cell
    exact_mod_cast (flow.sourceBounds cell).1
  exact network.real.routes_mono sourceNonnegative zeroRoutes (flow.lowerRoutes network) node

/-- Every realized routing on the original chart is bounded by the checked rational discharges. -/
theorem CheckedSegment.dischargeEnclosed (flow : CheckedSegment chart segment) (network : CheckedChart chart)
    {runoff actual : Fin chart.cells.length → ℝ}
    (sourceBounds : ∀ node, (segment.supplied chart node).Encloses (runoff node))
    (routes : network.real.Routes runoff actual) (node : Fin chart.cells.length) :
    (flow.discharge node).Encloses (actual node) :=
  ⟨network.real.routes_mono (fun cell => (sourceBounds cell).1) (flow.lowerRoutes network) routes node,
   network.real.routes_mono (fun cell => (sourceBounds cell).2) routes (flow.upperRoutes network) node⟩

theorem CheckedSegment.exportEnclosed (flow : CheckedSegment chart segment) (network : CheckedChart chart)
    {runoff actual : Fin chart.cells.length → ℝ}
    (sourceBounds : ∀ node, (segment.supplied chart node).Encloses (runoff node))
    (routes : network.real.Routes runoff actual) :
    flow.exported.Encloses (∑ node, actual node * network.real.exportFraction node) := by
  unfold Band.Encloses
  rw [network.real.export_eq_runoff routes, flow.exportLower, flow.exportUpper, cast_sumCells, cast_sumCells]
  exact ⟨Finset.sum_le_sum (fun cell _ => (sourceBounds cell).1),
    Finset.sum_le_sum (fun cell _ => (sourceBounds cell).2)⟩

theorem Target.realRateEndpoints (target : Target) (discharge : Band) :
    ((target.rates discharge).lower : ℝ) = excessPower target.factor target.cell.slope.lower discharge.lower target.critical ∧
    ((target.rates discharge).upper : ℝ) = excessPower target.factor target.cell.slope.upper discharge.upper target.critical := by
  simp [Target.rates, excessPower, Rat.cast_max, Rat.cast_mul, Rat.cast_sub]

theorem CheckedSegment.rateEnclosed (flow : CheckedSegment chart segment) (network : CheckedChart chart)
    (target : Target) (node : Fin chart.cells.length) {runoff actual : Fin chart.cells.length → ℝ} {slope : ℝ}
    (sourceBounds : ∀ cell, (segment.supplied chart cell).Encloses (runoff cell))
    (routes : network.real.Routes runoff actual) (slopeBounds : target.cell.slope.Encloses slope) :
    (target.rates (flow.discharge node)).Encloses (excessPower target.factor slope (actual node) target.critical) := by
  have flowBounds := flow.dischargeEnclosed network sourceBounds routes node
  have factorNonnegative : (0 : ℝ) ≤ target.factor := by exact_mod_cast target.factorNonnegative
  have slopeNonnegative : (0 : ℝ) ≤ target.cell.slope.lower := by exact_mod_cast target.slopeNonnegative
  have dischargeNonnegative := flow.lowerDischargeNonnegative network node
  obtain ⟨lower, upper⟩ := target.realRateEndpoints (flow.discharge node)
  exact ⟨lower ▸ excessPower_mono factorNonnegative slopeNonnegative dischargeNonnegative slopeBounds.1 flowBounds.1,
    upper ▸ excessPower_mono factorNonnegative (slopeNonnegative.trans slopeBounds.1)
      (dischargeNonnegative.trans flowBounds.1) slopeBounds.2 flowBounds.2⟩

/-- The affine increment used by the original replay bounds accumulated physical work at every time in this window. -/
theorem CheckedSegment.workEnclosed (flow : CheckedSegment chart segment) (network : CheckedChart chart)
    (target : Target) (node : Fin chart.cells.length)
    (runoff actual : ℝ → Fin chart.cells.length → ℝ) (slope : ℝ → ℝ)
    {initial time : ℝ} {initialBand : Band}
    (inWindow : time ∈ Icc (segment.window.lower : ℝ) (segment.window.upper : ℝ))
    (initialBounds : initialBand.Encloses initial)
    (runtime : ∀ instant ∈ Ioo (segment.window.lower : ℝ) time,
      (∀ cell, (segment.supplied chart cell).Encloses (runoff instant cell)) ∧
      network.real.Routes (runoff instant) (actual instant) ∧ target.cell.slope.Encloses (slope instant))
    (integrable : IntervalIntegrable (fun instant =>
        excessPower target.factor (slope instant) (actual instant node) target.critical)
      volume (segment.window.lower : ℝ) time) :
    let rate := fun instant => excessPower target.factor (slope instant) (actual instant node) target.critical
    let bound := target.rates (flow.discharge node)
    (initialBand.lower : ℝ) + (bound.lower : ℝ) * (time - (segment.window.lower : ℝ)) ≤
      workAt rate initial segment.window.lower time ∧
    workAt rate initial segment.window.lower time ≤
      (initialBand.upper : ℝ) + (bound.upper : ℝ) * (time - (segment.window.lower : ℝ)) := by
  refine workAt_enclosed inWindow.1 integrable initialBounds.1 initialBounds.2 ?_
  intro instant covered
  obtain ⟨sourceBounds, routes, slopeBounds⟩ := runtime instant covered
  exact flow.rateEnclosed network target node sourceBounds routes slopeBounds

theorem Clock.workEndpoint (clock : Clock) (window : Band) (threshold rate : ℚ) :
    ((clock.advance window threshold rate).work : ℝ) =
      (clock.work : ℝ) + (rate : ℝ) * ((window.upper : ℝ) - (window.lower : ℝ)) := by
  simp [Clock.advance, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]

/-- The original replay records the first contact of this affine envelope at the exact real time. -/
theorem Clock.firstInWindow (clock : Clock) (window : Band) (threshold rate : ℚ)
    (noPrior : clock.hit = none) (ordered : window.lower < window.upper)
    (below : clock.work < threshold) (reach : threshold ≤ clock.work + rate * (window.upper - window.lower)) :
    let hit := window.lower + (threshold - clock.work) / rate
    (clock.advance window threshold rate).hit = some hit ∧
    (hit : ℝ) ∈ Ioc (window.lower : ℝ) (window.upper : ℝ) ∧
    (clock.work : ℝ) + (rate : ℝ) * ((hit : ℝ) - (window.lower : ℝ)) = (threshold : ℝ) ∧
    ∀ time : ℝ, time < (hit : ℝ) →
      (clock.work : ℝ) + (rate : ℝ) * (time - (window.lower : ℝ)) < (threshold : ℝ) := by
  have realOrdered : (window.lower : ℝ) < (window.upper : ℝ) := by exact_mod_cast ordered
  have realBelow : (clock.work : ℝ) < (threshold : ℝ) := by exact_mod_cast below
  have realReach : (threshold : ℝ) ≤ (clock.work : ℝ) + (rate : ℝ) * ((window.upper : ℝ) - (window.lower : ℝ)) := by
    exact_mod_cast reach
  refine ⟨by simp [Clock.advance, noPrior, below, reach], ?_⟩
  simpa only [affineContact, Rat.cast_add, Rat.cast_sub, Rat.cast_div] using
    affineContact_spec realOrdered realBelow realReach

end

end GeoLean.RiverFormation.R01.InitiationOriginals
