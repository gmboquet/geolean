import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Centered variable-product Muskingum--Cunge mass balance

Todini, *A mass conservative and water storage consistent variable parameter
Muskingum-Cunge approach*, HESS 11, 1645--1659 (2007), gives a centered
product-difference identity in Appendix A, Eqs. (A3)--(A5), and a discrete
variable-product continuity balance in Eqs. (30)--(32).

Here `a n = [k ε]_n` and `b n = [k (1 - ε)]_n` are arbitrary field-valued
product parameters. Storage uses the same pair at a shared time boundary:
`S n = a n * I n + b n * O n`. The divided-difference results explicitly
require nonzero time steps. All results using trapezoidal halves explicitly
require `(2 : F) ≠ 0`, excluding characteristic two. The results starting from
the multiplied Eq. (32) need no time-step division and therefore do not add a
nonzero-step premise.

The finite-horizon theorem is exact telescoping of the adopted discrete
continuity equation. It does not assume positivity, a unit sum of routing
coefficients, or constant parameters. In particular, mass conservation here is
not inferred from Eq. (11): the corrigendum-corrected variable-time Eq. (52)
has coefficients that need not sum to one. No coefficient-residual theorem,
continuous-PDE accuracy claim, numerical replay, Newton convergence result, or
complete-paper proof is asserted.
-/

namespace GeoLean.Dynamics.MuskingumCungeMassBalance

open scoped BigOperators

/-- Storage at a time boundary, using the same inflow and outflow product
parameters on both adjacent intervals (Eq. (31)). -/
def storage {F : Type*} [Field F] (a b inflow outflow : F) : F :=
  a * inflow + b * outflow

/-- Signed trapezoidal net inflow volume over one time interval. -/
def trapezoidalNetFlux {F : Type*} [Field F]
    (dt inflowOld inflowNew outflowOld outflowNew : F) : F :=
  dt * ((inflowNew + inflowOld) - (outflowNew + outflowOld)) / 2

/-- Appendix A, Eq. (A3): the centered product difference is exact with
explicit nonzero time-step and halving denominators. -/
theorem centered_product_difference {F : Type*} [Field F]
    (aOld aNew bOld bNew dt : F) (hdt : dt ≠ 0) (hTwo : (2 : F) ≠ 0) :
    ((aNew + aOld) / 2) * ((bNew - bOld) / dt) +
        ((bNew + bOld) / 2) * ((aNew - aOld) / dt) =
      (aNew * bNew - aOld * bOld) / dt := by
  field_simp [hdt, hTwo]
  ring

/-- Appendix A, Eqs. (A3)--(A4), instantiated with `a = k ε` and `b = I`.
No constancy or differentiability premise is imposed on the discrete values. -/
theorem centered_inflow_product_difference {F : Type*} [Field F]
    (kOld kNew epsilonOld epsilonNew inflowOld inflowNew dt : F)
    (hdt : dt ≠ 0) (hTwo : (2 : F) ≠ 0) :
    ((kNew * epsilonNew + kOld * epsilonOld) / 2) *
          ((inflowNew - inflowOld) / dt) +
        ((inflowNew + inflowOld) / 2) *
          ((kNew * epsilonNew - kOld * epsilonOld) / dt) =
      (kNew * epsilonNew * inflowNew - kOld * epsilonOld * inflowOld) / dt := by
  exact centered_product_difference
    (kOld * epsilonOld) (kNew * epsilonNew) inflowOld inflowNew dt hdt hTwo

/-- Appendix A, Eqs. (A3) and (A5), instantiated with `a = k (1 - ε)` and
`b = O`. The product parameters remain independently indexed by time. -/
theorem centered_outflow_product_difference {F : Type*} [Field F]
    (kOld kNew epsilonOld epsilonNew outflowOld outflowNew dt : F)
    (hdt : dt ≠ 0) (hTwo : (2 : F) ≠ 0) :
    ((kNew * (1 - epsilonNew) + kOld * (1 - epsilonOld)) / 2) *
          ((outflowNew - outflowOld) / dt) +
        ((outflowNew + outflowOld) / 2) *
          ((kNew * (1 - epsilonNew) - kOld * (1 - epsilonOld)) / dt) =
      (kNew * (1 - epsilonNew) * outflowNew -
        kOld * (1 - epsilonOld) * outflowOld) / dt := by
  exact centered_product_difference
    (kOld * (1 - epsilonOld)) (kNew * (1 - epsilonNew))
    outflowOld outflowNew dt hdt hTwo

/-- One-step storage--flux balance from the divided variable-product
continuity premise in Eq. (30). -/
theorem one_step_storage_flux_of_divided_balance {F : Type*} [Field F]
    (aOld aNew bOld bNew inflowOld inflowNew outflowOld outflowNew dt : F)
    (hdt : dt ≠ 0) (hTwo : (2 : F) ≠ 0)
    (hbalance :
      (aNew * inflowNew - aOld * inflowOld) / dt +
          (bNew * outflowNew - bOld * outflowOld) / dt =
        (inflowNew + inflowOld) / 2 - (outflowNew + outflowOld) / 2) :
    storage aNew bNew inflowNew outflowNew - storage aOld bOld inflowOld outflowOld =
      trapezoidalNetFlux dt inflowOld inflowNew outflowOld outflowNew := by
  have hcombined :
      ((aNew * inflowNew - aOld * inflowOld) +
          (bNew * outflowNew - bOld * outflowOld)) / dt =
        (inflowNew + inflowOld) / 2 - (outflowNew + outflowOld) / 2 := by
    rw [add_div]
    exact hbalance
  have hmultiplied := (div_eq_iff hdt).mp hcombined
  unfold storage trapezoidalNetFlux
  field_simp [hTwo] at hmultiplied ⊢
  linear_combination hmultiplied

/-- One-step storage--flux balance directly from the multiplied Eq. (32).
This route requires neither time-step division nor a nonzero time-step premise. -/
theorem one_step_storage_flux_of_multiplied_balance {F : Type*} [Field F]
    (aOld aNew bOld bNew inflowOld inflowNew outflowOld outflowNew dt : F)
    (hTwo : (2 : F) ≠ 0)
    (hbalance :
      2 * aNew * inflowNew - 2 * aOld * inflowOld +
          2 * bNew * outflowNew - 2 * bOld * outflowOld =
        dt * (inflowNew + inflowOld) - dt * (outflowNew + outflowOld)) :
    storage aNew bNew inflowNew outflowNew - storage aOld bOld inflowOld outflowOld =
      trapezoidalNetFlux dt inflowOld inflowNew outflowOld outflowNew := by
  unfold storage trapezoidalNetFlux
  field_simp [hTwo]
  linear_combination hbalance

/-- Finite-horizon mass conservation by telescoping Eq. (30). No positivity,
unit-coefficient-sum, equal-time-step, or constant-parameter premise is used. -/
theorem finite_horizon_storage_flux_balance {F : Type*} [Field F]
    (a b inflow outflow dt : ℕ → F) (hdt : ∀ n, dt n ≠ 0)
    (hTwo : (2 : F) ≠ 0)
    (hbalance : ∀ n,
      (a (n + 1) * inflow (n + 1) - a n * inflow n) / dt n +
          (b (n + 1) * outflow (n + 1) - b n * outflow n) / dt n =
        (inflow (n + 1) + inflow n) / 2 - (outflow (n + 1) + outflow n) / 2)
    (N : ℕ) :
    storage (a N) (b N) (inflow N) (outflow N) -
        storage (a 0) (b 0) (inflow 0) (outflow 0) =
      ∑ n ∈ Finset.range N,
        trapezoidalNetFlux (dt n) (inflow n) (inflow (n + 1))
          (outflow n) (outflow (n + 1)) := by
  rw [← Finset.sum_range_sub
    (fun n => storage (a n) (b n) (inflow n) (outflow n)) N]
  apply Finset.sum_congr rfl
  intro n _hn
  exact one_step_storage_flux_of_divided_balance
    (a n) (a (n + 1)) (b n) (b (n + 1))
    (inflow n) (inflow (n + 1)) (outflow n) (outflow (n + 1))
    (dt n) (hdt n) hTwo (hbalance n)

/-- Finite-horizon mass conservation by telescoping the multiplied Eq. (32).
The absence of `hdt` is intentional: this printed finite equation is already
free of time-step denominators. -/
theorem finite_horizon_storage_flux_of_multiplied_balance {F : Type*} [Field F]
    (a b inflow outflow dt : ℕ → F) (hTwo : (2 : F) ≠ 0)
    (hbalance : ∀ n,
      2 * a (n + 1) * inflow (n + 1) - 2 * a n * inflow n +
          2 * b (n + 1) * outflow (n + 1) - 2 * b n * outflow n =
        dt n * (inflow (n + 1) + inflow n) -
          dt n * (outflow (n + 1) + outflow n))
    (N : ℕ) :
    storage (a N) (b N) (inflow N) (outflow N) -
        storage (a 0) (b 0) (inflow 0) (outflow 0) =
      ∑ n ∈ Finset.range N,
        trapezoidalNetFlux (dt n) (inflow n) (inflow (n + 1))
          (outflow n) (outflow (n + 1)) := by
  rw [← Finset.sum_range_sub
    (fun n => storage (a n) (b n) (inflow n) (outflow n)) N]
  apply Finset.sum_congr rfl
  intro n _hn
  exact one_step_storage_flux_of_multiplied_balance
    (a n) (a (n + 1)) (b n) (b (n + 1))
    (inflow n) (inflow (n + 1)) (outflow n) (outflow (n + 1))
    (dt n) hTwo (hbalance n)

#print axioms centered_product_difference
#print axioms centered_inflow_product_difference
#print axioms centered_outflow_product_difference
#print axioms one_step_storage_flux_of_divided_balance
#print axioms one_step_storage_flux_of_multiplied_balance
#print axioms finite_horizon_storage_flux_balance
#print axioms finite_horizon_storage_flux_of_multiplied_balance

end GeoLean.Dynamics.MuskingumCungeMassBalance
