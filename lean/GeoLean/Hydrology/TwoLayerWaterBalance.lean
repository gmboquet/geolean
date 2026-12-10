import GeoLean.Continuum.TimeIntegratedInventoryBalance

/-!
# Two-layer catchment water balance

All stores use the same areal units. Percolation transfers water from the
upper layer to the lower layer. Surface discharge, interflow, baseflow,
and the two free-water overflows leave the soil column before routing.
-/

namespace GeoLean.Hydrology.TwoLayerWaterBalance

open MeasureTheory Set
open GeoLean.Continuum.TimeIntegratedInventoryBalance (time_integrated_inventory_balance)

structure Fluxes where
  precipitation : ℝ
  surfaceRunoff : ℝ
  upperEvaporation : ℝ
  lowerEvaporation : ℝ
  percolation : ℝ
  interflow : ℝ
  upperOverflow : ℝ
  baseflow : ℝ
  lowerOverflow : ℝ

def Fluxes.upperRate (f : Fluxes) : ℝ :=
  f.precipitation - f.surfaceRunoff - f.upperEvaporation - f.percolation -
    f.interflow - f.upperOverflow

def Fluxes.lowerRate (f : Fluxes) : ℝ :=
  f.percolation - f.lowerEvaporation - f.baseflow - f.lowerOverflow

def Fluxes.evaporation (f : Fluxes) : ℝ :=
  f.upperEvaporation + f.lowerEvaporation

def Fluxes.unroutedRunoff (f : Fluxes) : ℝ :=
  f.surfaceRunoff + f.interflow + f.upperOverflow + f.baseflow + f.lowerOverflow

theorem Fluxes.storageRate_balance (f : Fluxes) :
    f.upperRate + f.lowerRate + (f.evaporation + f.unroutedRunoff) = f.precipitation := by
  unfold upperRate lowerRate evaporation unroutedRunoff
  ring

/-- Storage change equals accumulated precipitation less evaporation
and unrouted runoff on the same time interval. -/
theorem integrated_storage_balance (a b : ℝ) (upper lower : ℝ → ℝ) (flux : ℝ → Fluxes)
    (hrate : IntervalIntegrable (fun t => (flux t).upperRate + (flux t).lowerRate) volume a b)
    (hout : IntervalIntegrable (fun t => (flux t).evaporation + (flux t).unroutedRunoff) volume a b)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt upper (flux t).upperRate t)
    (hl : ∀ t ∈ uIcc a b, HasDerivAt lower (flux t).lowerRate t) :
    (upper b + lower b) - (upper a + lower a) +
      (∫ t in a..b, (flux t).evaporation + (flux t).unroutedRunoff) =
      ∫ t in a..b, (flux t).precipitation :=
  time_integrated_inventory_balance a b (fun t => upper t + lower t) _ _ _
    hrate hout (fun t ht => (hu t ht).add (hl t ht))
    (fun t _ => (flux t).storageRate_balance)

end GeoLean.Hydrology.TwoLayerWaterBalance
