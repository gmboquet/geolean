import GeoLean.Continuum.TimeIntegratedInventoryBalance
import GeoLean.Numerics.ContinuousToNumericalResidual

/-!
# Numerical residual for a finite-time spatial box balance

A validated `TimeBoxLaw` supplies the exact finite-time inventory balance once
its inventory derivative is known throughout the time interval. Approximations
of the inventory change, integrated boundary flux, and integrated source then
have a conservation residual bounded by their separate error tolerances. The
numerical error estimates remain obligations of the chosen method.
-/

namespace GeoLean.Numerics.TimeIntegratedBoxResidual

open MeasureTheory Set

/-- Compose the finite-time `TimeBoxLaw` inventory balance with the numerical
three-term residual bound. The computed storage is compared directly with the
change in the spatially integrated density over the oriented time interval. -/
theorem time_integrated_box_numerical_residual_bound
    {n : ℕ}
    (model : GeoLean.Continuum.TimeDependentBoxBalance.TimeBoxLaw n)
    (lawValid : model.law.Valid) (a b : ℝ)
    (computedStorage computedBoundaryFlux computedSource : ℝ)
    (storageError fluxError sourceError : ℝ)
    (inventoryDerivative : ∀ t ∈ uIcc a b,
      HasDerivAt
        (fun τ => ∫ x in Icc model.law.lower model.law.upper,
          model.density τ x)
        model.law.storageIntegral t)
    (storageBound :
      |computedStorage -
        ((∫ x in Icc model.law.lower model.law.upper, model.density b x) -
          (∫ x in Icc model.law.lower model.law.upper, model.density a x))| ≤
        storageError)
    (fluxBound :
      |computedBoundaryFlux - (b - a) * model.law.boundaryFlux| ≤ fluxError)
    (sourceBound :
      |computedSource - (b - a) * model.law.sourceIntegral| ≤ sourceError) :
    |computedStorage + computedBoundaryFlux - computedSource| ≤
      storageError + fluxError + sourceError := by
  exact
    GeoLean.Numerics.ContinuousToNumericalResidual.numerical_cell_residual_bound
      ((∫ x in Icc model.law.lower model.law.upper, model.density b x) -
        (∫ x in Icc model.law.lower model.law.upper, model.density a x))
      ((b - a) * model.law.boundaryFlux)
      ((b - a) * model.law.sourceIntegral)
      computedStorage computedBoundaryFlux computedSource
      storageError fluxError sourceError
      (GeoLean.Continuum.TimeIntegratedInventoryBalance.TimeBoxLaw.time_integrated_inventory_balance
        model lawValid a b inventoryDerivative)
      storageBound fluxBound sourceBound

#print axioms time_integrated_box_numerical_residual_bound

end GeoLean.Numerics.TimeIntegratedBoxResidual
