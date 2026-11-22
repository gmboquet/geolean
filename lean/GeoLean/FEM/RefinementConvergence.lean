import GeoLean.FEM.MeshPartition

/-! Conditional convergence for refinement error envelopes.

This module proves a generic real-sequence theorem. It does not assert that a
submitted finite mesh chain has an infinite extension or that future refinement
steps satisfy the uniform contraction hypothesis. -/

namespace GeoLean.FEM.RefinementConvergence

open Filter
open scoped Topology BigOperators

/-- A nonnegative ratio and a one-step contraction bound give the exact
geometric envelope at every natural-number level. -/
theorem geometric_envelope (E : ℕ → ℝ) (E0 ρ : ℝ)
    (ratio_nonnegative : 0 ≤ ρ) (initial : E 0 ≤ E0)
    (step : ∀ n, E (n + 1) ≤ ρ * E n) :
    ∀ n, E n ≤ E0 * ρ ^ n := by
  intro n
  induction n with
  | zero => simpa using initial
  | succ n induction =>
      calc
        E (n + 1) ≤ ρ * E n := step n
        _ ≤ ρ * (E0 * ρ ^ n) := mul_le_mul_of_nonneg_left induction ratio_nonnegative
        _ = E0 * ρ ^ (n + 1) := by ring

/-- If every future step satisfies a strict nonnegative contraction bound, a
nonnegative error sequence is squeezed to zero by its geometric envelope. -/
theorem geometric_envelope_tendsto_zero (E : ℕ → ℝ) (E0 ρ : ℝ)
    (nonnegative : ∀ n, 0 ≤ E n) (ratio_nonnegative : 0 ≤ ρ)
    (ratio_lt_one : ρ < 1) (initial : E 0 ≤ E0)
    (step : ∀ n, E (n + 1) ≤ ρ * E n) :
    Tendsto E atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall nonnegative)
    (Eventually.of_forall (geometric_envelope E E0 ρ ratio_nonnegative initial step)) ?_
  have decay : Tendsto (fun n : ℕ => ρ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one ratio_nonnegative ratio_lt_one
  simpa using (tendsto_const_nhds.mul decay :
    Tendsto (fun n : ℕ => E0 * ρ ^ n) atTop (𝓝 (E0 * 0)))

/-- Sum the certified differences of the actual finite refinement history. -/
theorem finite_qoi_telescoping (values radius : ℕ → ℝ) (steps : ℕ)
    (adjacent : ∀ i < steps, |values (i + 1) - values i| ≤ radius i) :
    |values steps - values 0| ≤ ∑ i ∈ Finset.range steps, radius i := by
  induction steps with
  | zero => simp
  | succ steps previous =>
    rw [Finset.sum_range_succ]
    calc
      _ ≤ |values (steps + 1) - values steps| + |values steps - values 0| := abs_sub_le _ _ _
      _ ≤ radius steps + ∑ i ∈ Finset.range steps, radius i :=
        add_le_add (adjacent steps (Nat.lt_succ_self steps))
          (previous fun i before => adjacent i (Nat.lt_trans before (Nat.lt_succ_self steps)))
      _ = _ := add_comm _ _

/-- A fine-state error and the original coarse-solve error bound the same reported quantity. -/
theorem finite_qoi_solver_enclosure (values radius : ℕ → ℝ) (steps : ℕ)
    (target delivered tail solver : ℝ)
    (adjacent : ∀ i < steps, |values (i + 1) - values i| ≤ radius i)
    (tailBound : |target - values steps| ≤ tail) (solverBound : |values 0 - delivered| ≤ solver) :
    |target - delivered| ≤ tail + (∑ i ∈ Finset.range steps, radius i) + solver := by
  have middle := finite_qoi_telescoping values radius steps adjacent
  calc
    _ ≤ |target - values steps| + |values steps - delivered| := abs_sub_le _ _ _
    _ ≤ tail + (|values steps - values 0| + |values 0 - delivered|) :=
      add_le_add tailBound (abs_sub_le _ _ _)
    _ ≤ tail + ((∑ i ∈ Finset.range steps, radius i) + solver) :=
      add_le_add_left (add_le_add middle solverBound) _
    _ = _ := (add_assoc _ _ _).symm

#print axioms finite_qoi_telescoping
#print axioms finite_qoi_solver_enclosure
#print axioms GeoLean.FEM.RefinementConvergence.geometric_envelope
#print axioms GeoLean.FEM.RefinementConvergence.geometric_envelope_tendsto_zero

end GeoLean.FEM.RefinementConvergence
