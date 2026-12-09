import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Finite-volume ice mass accounting

A discretized cell balance has surface input, basal melt, boundary export,
and antisymmetric exchange with neighboring cells. Summing all cells cancels
every internal exchange exactly. This is a conservation result for a stated
finite-volume approximation. It does not establish that a particular ice-sheet
simulator implements this approximation, nor determine its momentum, energy,
or constitutive equations.
-/

namespace GeoLean.Dynamics.FiniteVolumeIceMass

open scoped BigOperators

/-- Internal transfer from cell `j` into cell `i`. Antisymmetry of this
quantity is the shared-interface conservation condition. -/
def cellNextMass {n : ℕ} (mass surfaceInput basalMelt boundaryExport : Fin n → ℝ)
    (internalTransfer : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  mass i + surfaceInput i - basalMelt i - boundaryExport i +
    ∑ j : Fin n, internalTransfer i j

/-- Antisymmetric internal face fluxes make no contribution to total mass. -/
theorem internal_transfer_sum_zero {n : ℕ}
    (internalTransfer : Fin n → Fin n → ℝ)
    (antisymmetric : ∀ i j, internalTransfer i j = -internalTransfer j i) :
    (∑ i : Fin n, ∑ j : Fin n, internalTransfer i j) = 0 := by
  let total := ∑ i : Fin n, ∑ j : Fin n, internalTransfer i j
  have hswap : total = ∑ i : Fin n, ∑ j : Fin n, internalTransfer j i := by
    exact Finset.sum_comm
  have hneg : total = -total := by
    calc
      total = ∑ i : Fin n, ∑ j : Fin n, internalTransfer j i := hswap
      _ = ∑ i : Fin n, ∑ j : Fin n, -internalTransfer i j := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact antisymmetric j i
      _ = -total := by simp [total]
  linarith

/-- Summing the cellwise discrete conservation equation produces the global
ice-mass balance. Surface input, basal melt, and boundary export remain
explicit; no closure for any of them is inferred from conservation. -/
theorem global_ice_mass_balance {n : ℕ}
    (mass surfaceInput basalMelt boundaryExport : Fin n → ℝ)
    (internalTransfer : Fin n → Fin n → ℝ)
    (antisymmetric : ∀ i j, internalTransfer i j = -internalTransfer j i) :
    (∑ i : Fin n,
      cellNextMass mass surfaceInput basalMelt boundaryExport internalTransfer i) =
      (∑ i : Fin n, mass i) + (∑ i : Fin n, surfaceInput i) -
        (∑ i : Fin n, basalMelt i) -
          (∑ i : Fin n, boundaryExport i) := by
  simp only [cellNextMass]
  simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [internal_transfer_sum_zero internalTransfer antisymmetric]
  simp only [Finset.sum_add_distrib]
  ring

#print axioms internal_transfer_sum_zero
#print axioms global_ice_mass_balance

end GeoLean.Dynamics.FiniteVolumeIceMass
