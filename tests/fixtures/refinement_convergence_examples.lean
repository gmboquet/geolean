import GeoLean.FEM.RefinementConvergence

namespace GeoLean.RefinementConvergenceExamples

open Filter
open scoped Topology

/-- The exact rational example used by the public finite-chain certificate. -/
theorem geometric_example_bound (n : ℕ) :
    (1 / 2 : ℝ) * (521 / 680 : ℝ) ^ n ≤ (1 / 2 : ℝ) * (521 / 680 : ℝ) ^ n := by
  apply GeoLean.FEM.RefinementConvergence.geometric_envelope
    (E := fun n : ℕ => (1 / 2 : ℝ) * (521 / 680 : ℝ) ^ n)
    (E0 := (1 / 2 : ℝ)) (ρ := (521 / 680 : ℝ))
  · norm_num
  · simp
  · intro k
    rw [pow_succ]
    ring_nf
    exact le_rfl

/-- Conditional convergence of the same exact geometric envelope. -/
theorem geometric_example_tendsto :
    Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (521 / 680 : ℝ) ^ n) atTop (𝓝 0) := by
  apply GeoLean.FEM.RefinementConvergence.geometric_envelope_tendsto_zero
    (E0 := (1 / 2 : ℝ)) (ρ := (521 / 680 : ℝ))
  · intro n
    positivity
  · norm_num
  · norm_num
  · simp
  · intro n
    rw [pow_succ]
    ring_nf
    exact le_rfl

#print axioms geometric_example_bound
#print axioms geometric_example_tendsto

end GeoLean.RefinementConvergenceExamples
