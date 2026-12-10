import GeoLean.Dynamics.MuskingumCungeMassBalance
import GeoLean.Dynamics.MuskingumCungeCoefficients

/-!
# Mass balance for the corrigendum-corrected Muskingum--Cunge update

This module composes the corrected Eq. (52)/(53) outflow update with the
variable-product storage--flux balance.  The Eq. (38) substitutions are kept
explicitly as `a = (1 - d) * dt / (2 * c)` and
`b = (1 + d) * dt / (2 * c)`, i.e. the products `k * epsilon` and
`k * (1 - epsilon)` used by the source modules.

The results assume only the nonzero Courant numbers, time steps, and corrected
new-time denominators needed for the algebra.  They do not infer a unit sum of
routing coefficients, positivity, stability, or constant parameters.
-/

namespace GeoLean.Dynamics.MuskingumCungeCorrectedBalance

open scoped BigOperators

open GeoLean.Dynamics.MuskingumCungeMassBalance
open GeoLean.Dynamics.MuskingumCungeCoefficients

/-- The corrigendum-corrected Eq. (52)/(53) update implies the one-step
storage-minus-trapezoidal-net-flux balance after the exact Eq. (38)
substitutions. -/
theorem corrected_eq52_one_step_storage_flux_balance
    (cOld dOld cNew dNew dt inflowOld inflowNew outflowOld outflowNew : ℝ)
    (cOldNonzero : cOld ≠ 0) (cNewNonzero : cNew ≠ 0) (dtNonzero : dt ≠ 0)
    (newDenominatorNonzero : 1 + cNew + dNew ≠ 0)
    (outflowUpdate : outflowNew = correctedOutflow
      cOld dOld cNew dNew inflowNew inflowOld outflowOld) :
    storage ((1 - dNew) * dt / (2 * cNew)) ((1 + dNew) * dt / (2 * cNew))
        inflowNew outflowNew -
      storage ((1 - dOld) * dt / (2 * cOld)) ((1 + dOld) * dt / (2 * cOld))
        inflowOld outflowOld =
    trapezoidalNetFlux dt inflowOld inflowNew outflowOld outflowNew := by
  have correctedBalance := corrected_eq52_outflow_balance
    cOld dOld cNew dNew inflowNew inflowOld outflowOld
    cOldNonzero newDenominatorNonzero
  rw [← outflowUpdate] at correctedBalance
  apply one_step_storage_flux_of_multiplied_balance
    ((1 - dOld) * dt / (2 * cOld)) ((1 - dNew) * dt / (2 * cNew))
    ((1 + dOld) * dt / (2 * cOld)) ((1 + dNew) * dt / (2 * cNew))
    inflowOld inflowNew outflowOld outflowNew dt (by norm_num)
  field_simp [cOldNonzero, cNewNonzero, dtNonzero, newDenominatorNonzero] at correctedBalance ⊢
  linear_combination correctedBalance

/-- Finite-horizon telescoping of the corrigendum-corrected Eq. (52)/(53)
update for a shared nonzero time step.  The Courant numbers and product
parameters may vary.  A shared step is essential for direct telescoping:
Eq. (38) uses the current interval's `dt` in both old and new products, so
independently varying steps would otherwise give different definitions of the
shared boundary storage on adjacent intervals. -/
theorem corrected_eq52_finite_horizon_storage_flux_balance
    (c d inflow outflow : ℕ → ℝ) (dt : ℝ)
    (cNonzero : ∀ n, c n ≠ 0) (dtNonzero : dt ≠ 0)
    (newDenominatorNonzero : ∀ n, 1 + c (n + 1) + d (n + 1) ≠ 0)
    (outflowUpdate : ∀ n, outflow (n + 1) = correctedOutflow
      (c n) (d n) (c (n + 1)) (d (n + 1))
      (inflow (n + 1)) (inflow n) (outflow n))
    (N : ℕ) :
    storage ((1 - d N) * dt / (2 * c N)) ((1 + d N) * dt / (2 * c N))
        (inflow N) (outflow N) -
      storage ((1 - d 0) * dt / (2 * c 0)) ((1 + d 0) * dt / (2 * c 0))
        (inflow 0) (outflow 0) =
    ∑ n ∈ Finset.range N,
      trapezoidalNetFlux dt (inflow n) (inflow (n + 1))
        (outflow n) (outflow (n + 1)) := by
  rw [← Finset.sum_range_sub
    (fun n => storage ((1 - d n) * dt / (2 * c n))
      ((1 + d n) * dt / (2 * c n)) (inflow n) (outflow n)) N]
  apply Finset.sum_congr rfl
  intro n _hn
  exact corrected_eq52_one_step_storage_flux_balance
    (c n) (d n) (c (n + 1)) (d (n + 1)) dt
    (inflow n) (inflow (n + 1)) (outflow n) (outflow (n + 1))
    (cNonzero n) (cNonzero (n + 1)) dtNonzero
    (newDenominatorNonzero n) (outflowUpdate n)

#print axioms corrected_eq52_one_step_storage_flux_balance
#print axioms corrected_eq52_finite_horizon_storage_flux_balance
#print axioms storage
#print axioms trapezoidalNetFlux
#print axioms correctedOutflow

end GeoLean.Dynamics.MuskingumCungeCorrectedBalance
