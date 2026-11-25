import GeoLean.FEM.RefinedQoICoverage

/-! Interpret the selected refinement and reporting radii as closed intervals. -/
namespace GeoLean.FEM.RefinementEnclosure

open RefinedQoICoverage
open scoped BigOperators

/-- The finite numerical interval keeps the terminal, adjacent, and
original-solver bounds as distinct contributions to its width. -/
theorem finite_qoi_interval (values radius : ℕ → ℝ) (steps : ℕ)
    (target delivered tail solver : ℝ)
    (adjacent : ∀ i < steps, |values (i + 1) - values i| ≤ radius i)
    (tailBound : |target - values steps| ≤ tail) (solverBound : |values 0 - delivered| ≤ solver) :
    let width := tail + (∑ i ∈ Finset.range steps, radius i) + solver
    target ∈ Set.Icc (delivered - width) (delivered + width) := by
  have error := abs_le.mp (RefinementConvergence.finite_qoi_solver_enclosure values radius steps
    target delivered tail solver adjacent tailBound solverBound)
  exact ⟨by linarith only [error.1], by linarith only [error.2]⟩

/-- Printing the same selected total radius as endpoints preserves the
covered event, including points that lie exactly on an endpoint. -/
theorem reported_interval_iff {Ω : Type*} {selected : Selection} (trace : Trace Ω selected) (world : Ω) :
    trace.CoveredAt world ↔
      trace.target world ∈ Set.Icc (trace.reported world - (selected.radii.total : ℝ))
        (trace.reported world + (selected.radii.total : ℝ)) := by
  rw [Trace.CoveredAt, abs_le, Set.mem_Icc]
  exact ⟨fun ⟨lower, upper⟩ => ⟨by linarith only [lower], by linarith only [upper]⟩,
    fun ⟨lower, upper⟩ => ⟨by linarith only [lower], by linarith only [upper]⟩⟩

#print axioms finite_qoi_interval
#print axioms reported_interval_iff

end GeoLean.FEM.RefinementEnclosure
