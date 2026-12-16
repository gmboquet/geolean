import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! A conditional a posteriori bound for a uniformly contracting refinement family. -/

namespace GeoLean.Numerics.UniformRefinementTail

open Filter Topology

/-- A uniform ratio for all future adjacent-level differences yields a limit
and bounds the remaining numerical change at each refinement level. The
identification of the limit with an intended physical solution is a separate
consistency and uniqueness obligation. -/
theorem convergence_of_uniform_ratio {α : Type*} [MetricSpace α] [CompleteSpace α]
    (level : ℕ → α) {ratio firstBound : ℝ}
    (ratioNonnegative : 0 ≤ ratio) (ratioContracting : ratio < 1)
    (initial : dist (level 0) (level 1) ≤ firstBound)
    (uniform : ∀ n : ℕ, dist (level (n + 1)) (level (n + 2)) ≤ ratio * dist (level n) (level (n + 1))) :
    ∃ limit : α, Tendsto level atTop (𝓝 limit) ∧
      ∀ n : ℕ, dist (level n) limit ≤ firstBound * ratio ^ n / (1 - ratio) := by
  letI : Nonempty α := ⟨level 0⟩
  have bounds : ∀ n : ℕ, dist (level n) (level (n + 1)) ≤ firstBound * ratio ^ n := by
    intro n
    induction n with
    | zero => simpa only [pow_zero, mul_one] using initial
    | succ n ih =>
      calc
        dist (level (n + 1)) (level (n + 2)) ≤ ratio * dist (level n) (level (n + 1)) := uniform n
        _ ≤ ratio * (firstBound * ratio ^ n) := mul_le_mul_of_nonneg_left ih ratioNonnegative
        _ = firstBound * ratio ^ (n + 1) := by rw [pow_succ]; ring
  have cauchy := cauchySeq_of_le_geometric ratio firstBound ratioContracting bounds
  exact ⟨limUnder atTop level, cauchy.tendsto_limUnder,
    dist_le_of_le_geometric_of_tendsto ratio firstBound ratioContracting bounds cauchy.tendsto_limUnder⟩

end GeoLean.Numerics.UniformRefinementTail
