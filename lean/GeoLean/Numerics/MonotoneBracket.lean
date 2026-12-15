import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas

/-! A negative-slope sign bracket encloses exactly one zero. The caller proves continuity and strict decrease. -/
namespace GeoLean.Numerics.MonotoneBracket

open Set

theorem existsUnique_zero_of_decreasing_bracket {a b : ℝ} {f : ℝ → ℝ}
    (ordered : a ≤ b) (continuous : ContinuousOn f (Icc a b))
    (decreasing : StrictAntiOn f (Icc a b)) (leftSign : 0 ≤ f a) (rightSign : f b ≤ 0) :
    ∃! x, x ∈ Icc a b ∧ f x = 0 := by
  have zeroIn : (0 : ℝ) ∈ Icc (f b) (f a) := ⟨rightSign, leftSign⟩
  obtain ⟨x, hx, hxzero⟩ := intermediate_value_Icc' ordered continuous zeroIn
  refine ⟨x, ⟨hx, hxzero⟩, ?_⟩
  intro y hy
  rcases lt_trichotomy y x with hyx | heq | hxy
  · exact (ne_of_gt (decreasing hy.1 hx hyx) (hy.2.trans hxzero.symm)).elim
  · exact heq
  · exact (ne_of_lt (decreasing hx hy.1 hxy) (hy.2.trans hxzero.symm)).elim

end GeoLean.Numerics.MonotoneBracket
