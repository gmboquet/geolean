import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Lean.Elab.Tactic.Omega

/-!
# A conservative one-cell model with a derived causal response

This is an explicit, reduced dynamical regime relevant to response-function
models such as LARMIP-2. Storage changes by forcing minus discharge. The
additional constitutive closure says discharge is `(1 - a)` times storage.
That closure is a scientific assumption, not a consequence of conservation.
With zero initial storage, the response kernel follows by induction; it is
not postulated. No claim is made that any of LARMIP-2's 16 ice-sheet models
obeys this one-cell closure.
-/

namespace GeoLean.Dynamics.LinearMassBalanceResponse

/-- Storage of a one-cell conservation system with zero initial anomaly. -/
def storage (a : ℝ) (forcing : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => a * storage a forcing t + forcing t

/-- Linear discharge closure for the one-cell model. -/
def discharge (a : ℝ) (stored : ℕ → ℝ) (t : ℕ) : ℝ :=
  (1 - a) * stored t

/-- The recurrence is exactly source minus discharge mass conservation. -/
theorem storage_obeys_mass_balance (a : ℝ) (forcing : ℕ → ℝ) (t : ℕ) :
    storage a forcing (t + 1) =
      storage a forcing t + forcing t - discharge a (storage a forcing) t := by
  simp only [storage, discharge]
  ring

/-- The local balance telescopes to integrated mass conservation over every
finite time window. -/
theorem cumulative_mass_balance (a : ℝ) (forcing : ℕ → ℝ) (t : ℕ) :
    storage a forcing t +
      ∑ k ∈ Finset.range t, discharge a (storage a forcing) k =
        ∑ k ∈ Finset.range t, forcing k := by
  induction t with
  | zero => simp [storage]
  | succ t ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      rw [storage_obeys_mass_balance]
      linear_combination ih

/-- Conservation plus the stated linear discharge closure yields a strict
causal impulse response. The kernel is derived from the recurrence. -/
theorem storage_eq_response_sum (a : ℝ) (forcing : ℕ → ℝ) (t : ℕ) :
    storage a forcing t =
      ∑ k ∈ Finset.range t, forcing k * a ^ (t - 1 - k) := by
  induction t with
  | zero => simp [storage]
  | succ t ih =>
      calc
        storage a forcing (t + 1) =
            a * storage a forcing t + forcing t := rfl
        _ = a * (∑ k ∈ Finset.range t,
              forcing k * a ^ (t - 1 - k)) + forcing t := by rw [ih]
        _ = (∑ k ∈ Finset.range t,
              forcing k * a ^ (t - k)) + forcing t := by
            rw [Finset.mul_sum]
            congr 1
            apply Finset.sum_congr rfl
            intro k hk
            have hkt : k < t := Finset.mem_range.mp hk
            have hpow : t - k = (t - 1 - k) + 1 := by omega
            rw [hpow, pow_succ]
            ring
        _ = ∑ k ∈ Finset.range (t + 1),
              forcing k * a ^ ((t + 1) - 1 - k) := by
            rw [Finset.sum_range_succ]
            simp

/-- A positive-lag kernel for the derived strict causal response. -/
def responseKernel (a : ℝ) (lag : ℕ) : ℝ := a ^ (lag - 1)

/-- Nonnegative retention and nonnegative forcing preserve nonnegative
storage; this is a physical admissibility condition for this reduced model. -/
theorem storage_nonnegative (a : ℝ) (forcing : ℕ → ℝ)
    (ha : 0 ≤ a) (hf : ∀ t, 0 ≤ forcing t) (t : ℕ) :
    0 ≤ storage a forcing t := by
  induction t with
  | zero => simp [storage]
  | succ t ih =>
      rw [storage]
      exact add_nonneg (mul_nonneg ha ih) (hf t)

theorem responseKernel_nonnegative (a : ℝ) (ha : 0 ≤ a) (lag : ℕ) :
    0 ≤ responseKernel a lag := by
  exact pow_nonneg ha _

theorem storage_eq_strict_causal_convolution
    (a : ℝ) (forcing : ℕ → ℝ) (t : ℕ) :
    storage a forcing t =
      ∑ k ∈ Finset.range t,
        forcing k * responseKernel a (t - k) := by
  rw [storage_eq_response_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkt : k < t := Finset.mem_range.mp hk
  have hindex : (t - k) - 1 = t - 1 - k := by omega
  simp [responseKernel, hindex]

#print axioms storage_obeys_mass_balance
#print axioms cumulative_mass_balance
#print axioms storage_eq_response_sum
#print axioms storage_nonnegative
#print axioms responseKernel_nonnegative
#print axioms storage_eq_strict_causal_convolution

end GeoLean.Dynamics.LinearMassBalanceResponse
