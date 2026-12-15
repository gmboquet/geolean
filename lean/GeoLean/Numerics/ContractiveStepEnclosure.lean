import Mathlib.Topology.MetricSpace.Contracting

/-!
# Residual enclosures for a family of implicit steps

For every admissible input the step map sends a common closed domain into
itself. One trial and a uniform residual bound then enclose all fixed points.
The observation bound transports this enclosure through a Lipschitz map.
-/

namespace GeoLean.Numerics.ContractiveStepEnclosure

open Function Set
open scoped NNReal

theorem fixedPoint_enclosed {X I : Type*} [MetricSpace X] [CompleteSpace X]
    {domain : Set X} (closed : IsClosed domain) (trial : domain)
    (step : I → domain → domain) {gain : ℝ≥0} {defect : ℝ}
    (contractive : ∀ u, ContractingWith gain (step u))
    (residual : ∀ u, dist trial (step u trial) ≤ defect) (u : I) :
    ∃! x : domain, IsFixedPt (step u) x ∧ dist trial x ≤ defect / (1 - gain) := by
  letI : Nonempty domain := ⟨trial⟩
  letI : CompleteSpace domain := closed.isComplete.completeSpace_coe
  have hc := contractive u
  refine ⟨ContractingWith.fixedPoint (step u) hc, ⟨hc.fixedPoint_isFixedPt, ?_⟩, ?_⟩
  · exact (hc.dist_fixedPoint_le trial).trans
      ((div_le_div_iff_of_pos_right hc.one_sub_K_pos).2 (residual u))
  · intro y hy
    exact hc.fixedPoint_unique hy.1

theorem observation_enclosed {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {trial closing : X} {radius : ℝ} (observe : X → Y) {gain : ℝ≥0}
    (stable : LipschitzWith gain observe) (enclosed : dist trial closing ≤ radius) :
    dist (observe trial) (observe closing) ≤ (gain : ℝ) * radius :=
  (stable.dist_le_mul trial closing).trans
    (mul_le_mul_of_nonneg_left enclosed (NNReal.coe_nonneg gain))

end GeoLean.Numerics.ContractiveStepEnclosure
