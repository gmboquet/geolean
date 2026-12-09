import GeoLean.Continuum.TimeDependentBoxBalance
import GeoLean.Numerics.ContinuousToNumericalResidual

/-!
# Numerical residual for a time-dependent conservation field

A validated fixed-box field model gives the exact inventory ODE. If a
numerical method supplies independent bounds for its inventory-rate,
boundary-flux and source approximations, the calculated conservation
residual is bounded by their sum. This is a compositional proof from the
local field equation through integration and time differentiation to a
numerical V&V condition. The error bounds remain obligations of the chosen
algorithm, mesh and regime.
-/

namespace GeoLean.Numerics.TimeDependentBoxResidual

open MeasureTheory Set

/-- Source-bound field and analytic conditions plus numerical error bounds
imply a bound on the computed time-dependent cell residual. -/
theorem numerical_inventory_residual_bound
    {n : ℕ}
    (model : GeoLean.Continuum.TimeDependentBoxBalance.TimeBoxLaw n)
    (valid : model.Valid)
    (computedInventoryRate computedBoundaryFlux computedSource : ℝ)
    (rateError fluxError sourceError : ℝ)
    (rateBound :
      |computedInventoryRate -
        deriv (fun τ => ∫ x in Icc model.law.lower model.law.upper,
          model.density τ x) model.time| ≤ rateError)
    (fluxBound : |computedBoundaryFlux - model.law.boundaryFlux| ≤ fluxError)
    (sourceBound : |computedSource - model.law.sourceIntegral| ≤ sourceError) :
    |computedInventoryRate + computedBoundaryFlux - computedSource| ≤
      rateError + fluxError + sourceError := by
  exact GeoLean.Numerics.ContinuousToNumericalResidual.numerical_cell_residual_bound
    (deriv (fun τ => ∫ x in Icc model.law.lower model.law.upper,
      model.density τ x) model.time)
    model.law.boundaryFlux model.law.sourceIntegral
    computedInventoryRate computedBoundaryFlux computedSource
    rateError fluxError sourceError (model.inventory_balance valid)
    rateBound fluxBound sourceBound

#print axioms numerical_inventory_residual_bound

end GeoLean.Numerics.TimeDependentBoxResidual
