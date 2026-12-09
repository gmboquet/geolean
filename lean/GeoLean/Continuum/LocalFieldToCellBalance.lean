import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Local conservation law to control-volume balance

The quantity represented by `storageRate` can be mass, one momentum
component, energy, charge, or an elemental species. The physical field law
and flux differentiability are explicit premises. Theorems here do not
select a material closure, a domain, an observation law, or a numerical
discretization for a paper.
-/

namespace GeoLean.Continuum.LocalFieldToCellBalance

open intervalIntegral MeasureTheory Set

/-- Integrate a one-dimensional local conservation law over an oriented
interval. The outward boundary flux is `flux b - flux a`. -/
theorem interval_balance_of_local_conservation
    (a b : ℝ) (storageRate flux fluxDerivative source : ℝ → ℝ)
    (storageIntegrable : IntervalIntegrable storageRate volume a b)
    (derivativeIntegrable : IntervalIntegrable fluxDerivative volume a b)
    (fluxDerivativeLaw : ∀ x ∈ uIcc a b,
      HasDerivAt flux (fluxDerivative x) x)
    (localConservation : ∀ x ∈ uIcc a b,
      storageRate x + fluxDerivative x = source x) :
    (∫ x in a..b, storageRate x) + flux b - flux a =
      ∫ x in a..b, source x := by
  have hFTC : (∫ x in a..b, fluxDerivative x) = flux b - flux a :=
    integral_eq_sub_of_hasDerivAt fluxDerivativeLaw derivativeIntegrable
  have hLocal :
      (∫ x in a..b, storageRate x + fluxDerivative x) =
        ∫ x in a..b, source x := by
    apply integral_congr
    intro x hx
    exact localConservation x hx
  rw [integral_add storageIntegrable derivativeIntegrable] at hLocal
  linarith

/-- The internal interface flux cancels when two adjacent cells obey their
own balances. This does not assume a particular constitutive flux. -/
theorem adjacent_cell_internal_flux_cancels
    (leftRate rightRate leftSource rightSource
      fluxLeft fluxInterface fluxRight : ℝ)
    (leftBalance :
      leftRate + fluxInterface - fluxLeft = leftSource)
    (rightBalance :
      rightRate + fluxRight - fluxInterface = rightSource) :
    leftRate + rightRate + fluxRight - fluxLeft =
      leftSource + rightSource := by
  linarith

/-- The integrated storage rate is zero in a source-free cell whose boundary
fluxes agree. This is a consequence of the local law, not a numerical test. -/
theorem source_free_closed_cell_rate_zero
    (a b : ℝ) (storageRate flux fluxDerivative : ℝ → ℝ)
    (storageIntegrable : IntervalIntegrable storageRate volume a b)
    (derivativeIntegrable : IntervalIntegrable fluxDerivative volume a b)
    (fluxDerivativeLaw : ∀ x ∈ uIcc a b,
      HasDerivAt flux (fluxDerivative x) x)
    (localConservation : ∀ x ∈ uIcc a b,
      storageRate x + fluxDerivative x = 0)
    (closedBoundary : flux a = flux b) :
    (∫ x in a..b, storageRate x) = 0 := by
  have h := interval_balance_of_local_conservation a b storageRate flux
    fluxDerivative (fun _ => 0) storageIntegrable derivativeIntegrable
    fluxDerivativeLaw localConservation
  simp only [intervalIntegral.integral_zero] at h
  rw [closedBoundary] at h
  linarith

#print axioms interval_balance_of_local_conservation
#print axioms adjacent_cell_internal_flux_cancels
#print axioms source_free_closed_cell_rate_zero

end GeoLean.Continuum.LocalFieldToCellBalance
