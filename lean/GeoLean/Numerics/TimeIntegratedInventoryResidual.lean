import GeoLean.Continuum.TimeIntegratedInventoryBalance
import GeoLean.Numerics.ContinuousToNumericalResidual

/-!
# Numerical residual for a finite-time inventory balance

A finite-step method approximates the exact storage change, integrated boundary
flux, and integrated source. Independent error bounds for those three computed
quantities bound its conservation residual. The analytic balance supplies the
exact identity; the numerical error estimates remain caller obligations.
-/

namespace GeoLean.Numerics.TimeIntegratedInventoryResidual

open MeasureTheory Set

/-- Compose the finite-time-integrated inventory balance with the three-term
numerical cell residual bound. All three approximation tolerances are explicit. -/
theorem numerical_time_integrated_inventory_residual_bound
    (a b : ℝ) (inventory inventoryRate boundaryFlux source : ℝ → ℝ)
    (computedStorage computedBoundaryFlux computedSource : ℝ)
    (storageError fluxError sourceError : ℝ)
    (rateIntegrable : IntervalIntegrable inventoryRate volume a b)
    (fluxIntegrable : IntervalIntegrable boundaryFlux volume a b)
    (inventoryDerivative : ∀ t ∈ uIcc a b,
      HasDerivAt inventory (inventoryRate t) t)
    (localLaw : ∀ t ∈ uIcc a b,
      inventoryRate t + boundaryFlux t = source t)
    (storageBound :
      |computedStorage - (inventory b - inventory a)| ≤ storageError)
    (fluxBound :
      |computedBoundaryFlux - (∫ t in a..b, boundaryFlux t)| ≤ fluxError)
    (sourceBound :
      |computedSource - (∫ t in a..b, source t)| ≤ sourceError) :
    |computedStorage + computedBoundaryFlux - computedSource| ≤
      storageError + fluxError + sourceError := by
  exact
    GeoLean.Numerics.ContinuousToNumericalResidual.numerical_cell_residual_bound
      (inventory b - inventory a) (∫ t in a..b, boundaryFlux t)
      (∫ t in a..b, source t)
      computedStorage computedBoundaryFlux computedSource
      storageError fluxError sourceError
      (GeoLean.Continuum.TimeIntegratedInventoryBalance.time_integrated_inventory_balance
        a b inventory inventoryRate boundaryFlux source rateIntegrable
        fluxIntegrable inventoryDerivative localLaw)
      storageBound fluxBound sourceBound

#print axioms numerical_time_integrated_inventory_residual_bound

end GeoLean.Numerics.TimeIntegratedInventoryResidual
