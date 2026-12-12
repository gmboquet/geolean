import GeoLean.Numerics.ContinuousToNumericalResidual
import Mathlib.Tactic

/-!
# Bounded control-volume balances for the air2stream source model

This module isolates the lumped reacting-volume premises in Toffolon and
Piccolroaz (2015), DOI `10.1088/1748-9326/10/11/114011`, main Eq. (1).
The energy balance, constant density and heat capacity, flow-weighted inflow
enthalpy, and mass balance are explicit hypotheses.  In particular, the
printed `V*dT/dt` structure is not silently augmented with a volume-storage
term, and no separate spatial mass PDE is asserted to have been solved.

The numerical residual theorem reuses the shared three-term conservation-error
bridge.  Its exact balance is the declared lumped energy equation; computed
storage, advective export and surface source errors remain caller obligations.
-/

namespace GeoLean.Hydrology.Air2StreamBalances

open GeoLean.Numerics.ContinuousToNumericalResidual

noncomputable section

/-- Constant-density mass storage and net discharge form an explicit
control-volume mass premise.  It does not assert that the article supplied or
solved a separate mass PDE. -/
theorem constant_density_mass_balance
    (ρ volumeRate inflowDischarge outflowDischarge : ℝ)
    (hρ : ρ ≠ 0)
    (hmass : ρ * volumeRate = ρ * (inflowDischarge - outflowDischarge)) :
    volumeRate = inflowDischarge - outflowDischarge := mul_left_cancel₀ hρ hmass

/-- At fixed volume, the same explicit mass premise reduces to discharge
continuity.  The inherited route-level mass obligation remains separate. -/
theorem constant_volume_discharge_continuity
    (ρ inflowDischarge outflowDischarge : ℝ)
    (hρ : ρ ≠ 0)
    (hmass : ρ * 0 = ρ * (inflowDischarge - outflowDischarge)) :
    inflowDischarge = outflowDischarge := by
  have h := constant_density_mass_balance ρ 0 inflowDischarge outflowDischarge hρ hmass
  linarith

/-- Main Eqs. (1), (3), and (5) reduce to the temperature ODE when the affine
heat flux and the fictitious flow-weighted inflow temperature are supplied as
constitutive premises. -/
theorem temperature_ode_of_lumped_energy_balance
    (ρ cp V Tdot A H inflowHeat Q Tw h₀ hₐ h_w Ta That : ℝ)
    (hρcp : ρ * cp ≠ 0) (hV : V ≠ 0)
    (hbalance : ρ * cp * V * Tdot = A * H + ρ * cp * (inflowHeat - Q * Tw))
    (hflux : H = ρ * cp * (h₀ + hₐ * Ta - h_w * Tw))
    (hinflow : inflowHeat = Q * That) :
    Tdot = (A / V) * (h₀ + hₐ * Ta - h_w * Tw) + (Q / V) * (That - Tw) := by
  rw [hflux, hinflow] at hbalance
  apply mul_left_cancel₀ hρcp
  field_simp [hV]
  nlinarith [hbalance]

/-- Exact instantaneous energy balance in storage-plus-outward-flux form. -/
theorem lumped_energy_balance_storage_flux
    (ρ cp V Tdot A H inflowHeat Q Tw : ℝ)
    (hbalance : ρ * cp * V * Tdot = A * H + ρ * cp * (inflowHeat - Q * Tw)) :
    ρ * cp * V * Tdot + ρ * cp * (Q * Tw - inflowHeat) = A * H := by
  nlinarith [hbalance]

/-- Independent storage, advective-export, and surface-source approximation
errors bound the computed lumped energy residual. -/
theorem numerical_lumped_energy_residual_bound
    (ρ cp V Tdot A H inflowHeat Q Tw : ℝ)
    (computedStorage computedExport computedSource : ℝ)
    (storageError exportError sourceError : ℝ)
    (hbalance : ρ * cp * V * Tdot = A * H + ρ * cp * (inflowHeat - Q * Tw))
    (hstorage : |computedStorage - ρ * cp * V * Tdot| ≤ storageError)
    (hexport : |computedExport - ρ * cp * (Q * Tw - inflowHeat)| ≤ exportError)
    (hsource : |computedSource - A * H| ≤ sourceError) :
    |computedStorage + computedExport - computedSource| ≤
      storageError + exportError + sourceError := by
  exact numerical_cell_residual_bound
    (ρ * cp * V * Tdot) (ρ * cp * (Q * Tw - inflowHeat)) (A * H)
    computedStorage computedExport computedSource storageError exportError sourceError
    (lumped_energy_balance_storage_flux ρ cp V Tdot A H inflowHeat Q Tw hbalance)
    hstorage hexport hsource

#print axioms constant_density_mass_balance
#print axioms constant_volume_discharge_continuity
#print axioms temperature_ode_of_lumped_energy_balance
#print axioms lumped_energy_balance_storage_flux
#print axioms numerical_lumped_energy_residual_bound

end

end GeoLean.Hydrology.Air2StreamBalances
