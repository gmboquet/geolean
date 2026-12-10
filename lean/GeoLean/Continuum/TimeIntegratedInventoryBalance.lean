import GeoLean.Continuum.TimeDependentBoxBalance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# Finite-time-integrated inventory balance

The fundamental theorem of calculus converts an inventory-rate identity into a
finite change of inventory. Integrating the local conservation law over the
same oriented time interval then gives the finite-time storage/flux/source
balance. No ordering of the endpoints is required.
-/

namespace GeoLean.Continuum.TimeIntegratedInventoryBalance

open MeasureTheory Set

/-- Integrate `inventoryRate + boundaryFlux = source` over a finite oriented
time interval. The inventory derivative and local law are required throughout
`uIcc a b`; the two integrated terms on the left are interval integrable. -/
theorem time_integrated_inventory_balance
    (a b : ℝ) (inventory inventoryRate boundaryFlux source : ℝ → ℝ)
    (rateIntegrable : IntervalIntegrable inventoryRate volume a b)
    (fluxIntegrable : IntervalIntegrable boundaryFlux volume a b)
    (inventoryDerivative : ∀ t ∈ uIcc a b,
      HasDerivAt inventory (inventoryRate t) t)
    (localLaw : ∀ t ∈ uIcc a b,
      inventoryRate t + boundaryFlux t = source t) :
    inventory b - inventory a + (∫ t in a..b, boundaryFlux t) =
      ∫ t in a..b, source t := by
  have rateIntegral : (∫ t in a..b, inventoryRate t) =
      inventory b - inventory a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      inventoryDerivative rateIntegrable
  calc
    inventory b - inventory a + (∫ t in a..b, boundaryFlux t) =
        (∫ t in a..b, inventoryRate t) + ∫ t in a..b, boundaryFlux t := by
      rw [rateIntegral]
    _ = ∫ t in a..b, (inventoryRate t + boundaryFlux t) :=
      (intervalIntegral.integral_add rateIntegrable fluxIntegrable).symm
    _ = ∫ t in a..b, source t := intervalIntegral.integral_congr localLaw

/-- Finite-time balance for the spatial inventory carried by a `TimeBoxLaw`
whose box fields are time-independent. The single-time `TimeBoxLaw.Valid`
structure is intentionally insufficient here: the caller supplies validity of
the box law and the inventory derivative throughout the whole time interval. -/
theorem TimeBoxLaw.time_integrated_inventory_balance
    {n : ℕ}
    (model : GeoLean.Continuum.TimeDependentBoxBalance.TimeBoxLaw n)
    (lawValid : model.law.Valid) (a b : ℝ)
    (inventoryDerivative : ∀ t ∈ uIcc a b,
      HasDerivAt
        (fun τ => ∫ x in Icc model.law.lower model.law.upper,
          model.density τ x)
        model.law.storageIntegral t) :
    (∫ x in Icc model.law.lower model.law.upper, model.density b x) -
        (∫ x in Icc model.law.lower model.law.upper, model.density a x) +
      (b - a) * model.law.boundaryFlux =
        (b - a) * model.law.sourceIntegral := by
  have integrated :=
    GeoLean.Continuum.TimeIntegratedInventoryBalance.time_integrated_inventory_balance a b
    (fun τ => ∫ x in Icc model.law.lower model.law.upper, model.density τ x)
    (fun _ => model.law.storageIntegral)
    (fun _ => model.law.boundaryFlux) (fun _ => model.law.sourceIntegral)
    intervalIntegrable_const intervalIntegrable_const inventoryDerivative
    (fun _ _ => model.law.exact_balance lawValid)
  simpa only [intervalIntegral.integral_const, smul_eq_mul] using integrated

#print axioms time_integrated_inventory_balance
#print axioms TimeBoxLaw.time_integrated_inventory_balance

end GeoLean.Continuum.TimeIntegratedInventoryBalance
