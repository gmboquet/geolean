import GeoLean.Continuum.LocalFieldToBoxBalance
import Mathlib.Tactic

/-!
# From an exact control-volume balance to a numerical residual bound

An exact integral balance can be supplied by `LocalFieldToBoxBalance` or
another conservation theorem. A numerical scheme replaces the integrated
storage, boundary flux, and source with approximations. Their separately
justified errors bound the observed conservation residual. This theorem does
not infer error budgets from an algorithm; consistency, quadrature, solver,
and measurement estimates must be established by the caller.
-/

namespace GeoLean.Numerics.ContinuousToNumericalResidual

/-- The conservation residual of approximate cell terms is bounded by the
sum of independently justified errors in storage, boundary flux and source. -/
theorem numerical_cell_residual_bound
    (exactStorage exactBoundaryFlux exactSource : ℝ)
    (computedStorage computedBoundaryFlux computedSource : ℝ)
    (storageError fluxError sourceError : ℝ)
    (exactBalance : exactStorage + exactBoundaryFlux = exactSource)
    (storageBound : |computedStorage - exactStorage| ≤ storageError)
    (fluxBound : |computedBoundaryFlux - exactBoundaryFlux| ≤ fluxError)
    (sourceBound : |computedSource - exactSource| ≤ sourceError) :
    |computedStorage + computedBoundaryFlux - computedSource| ≤
      storageError + fluxError + sourceError := by
  have hResidual :
      computedStorage + computedBoundaryFlux - computedSource =
        (computedStorage - exactStorage) +
          (computedBoundaryFlux - exactBoundaryFlux) -
            (computedSource - exactSource) := by
    linarith
  rw [hResidual]
  calc
    |(computedStorage - exactStorage) +
        (computedBoundaryFlux - exactBoundaryFlux) -
          (computedSource - exactSource)| ≤
        |(computedStorage - exactStorage) +
          (computedBoundaryFlux - exactBoundaryFlux)| +
          |computedSource - exactSource| := by
      simpa only [sub_eq_add_neg, abs_neg] using
        (abs_add_le
          ((computedStorage - exactStorage) +
            (computedBoundaryFlux - exactBoundaryFlux))
          (-(computedSource - exactSource)))
    _ ≤ |computedStorage - exactStorage| +
        |computedBoundaryFlux - exactBoundaryFlux| +
          |computedSource - exactSource| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ storageError + fluxError + sourceError := by
      gcongr

/-- Composition of the local field-to-box theorem with the numerical
residual bound. A source-specific `BoxLaw.Valid` establishes the continuous
balance; the numerical method must independently justify its three errors. -/
theorem box_numerical_residual_bound
    {n : ℕ}
    (law : GeoLean.Continuum.LocalFieldToBoxBalance.BoxLaw n)
    (valid : law.Valid)
    (computedStorage computedBoundaryFlux computedSource : ℝ)
    (storageError fluxError sourceError : ℝ)
    (storageBound : |computedStorage - law.storageIntegral| ≤ storageError)
    (fluxBound : |computedBoundaryFlux - law.boundaryFlux| ≤ fluxError)
    (sourceBound : |computedSource - law.sourceIntegral| ≤ sourceError) :
    |computedStorage + computedBoundaryFlux - computedSource| ≤
      storageError + fluxError + sourceError := by
  exact numerical_cell_residual_bound law.storageIntegral law.boundaryFlux
    law.sourceIntegral computedStorage computedBoundaryFlux computedSource
    storageError fluxError sourceError (law.exact_balance valid)
    storageBound fluxBound sourceBound

#print axioms numerical_cell_residual_bound
#print axioms box_numerical_residual_bound

end GeoLean.Numerics.ContinuousToNumericalResidual
