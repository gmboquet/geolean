import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Conditional transport of one signed candidate-to-physical discrepancy
through a registered location, scale and regime change. -/
namespace GeoLean.Validation.DiscrepancyTransfer

inductive Stage
  | anchor
  | relocated
  | rescaled
  | target
  deriving DecidableEq

structure Path where
  candidate : Stage → ℝ
  physical : Stage → ℝ

def Path.discrepancy (path : Path) (stage : Stage) : ℝ :=
  path.candidate stage - path.physical stage

structure Budget where
  anchor : ℚ
  extrapolation : ℚ
  scale : ℚ
  regime : ℚ
  deriving DecidableEq

def Budget.total (budget : Budget) : ℚ :=
  budget.anchor + budget.extrapolation + budget.scale + budget.regime

def Budget.Valid (budget : Budget) : Prop :=
  0 ≤ budget.anchor ∧ 0 ≤ budget.extrapolation ∧ 0 ≤ budget.scale ∧ 0 ≤ budget.regime

instance (budget : Budget) : Decidable budget.Valid := by
  unfold Budget.Valid
  infer_instance

structure Warranted (path : Path) (budget : Budget) : Prop where
  anchor : |path.discrepancy .anchor| ≤ (budget.anchor : ℝ)
  extrapolation :
    |path.discrepancy .relocated - path.discrepancy .anchor| ≤ (budget.extrapolation : ℝ)
  scale :
    |path.discrepancy .rescaled - path.discrepancy .relocated| ≤ (budget.scale : ℝ)
  regime :
    |path.discrepancy .target - path.discrepancy .rescaled| ≤ (budget.regime : ℝ)

private theorem step {before after cap radius : ℝ}
    (enclosed : |before| ≤ cap) (changeBound : |after - before| ≤ radius) :
    |after| ≤ cap + radius := by
  calc
    |after| = |before + (after - before)| := by rw [add_comm, sub_add_cancel]
    _ ≤ |before| + |after - before| := abs_add_le _ _
    _ ≤ cap + radius := add_le_add enclosed changeBound

theorem Warranted.prefix_bounds {path : Path} {budget : Budget} (evidence : Warranted path budget) :
    |path.discrepancy .relocated| ≤ ((budget.anchor + budget.extrapolation : ℚ) : ℝ) ∧
    |path.discrepancy .rescaled| ≤ ((budget.anchor + budget.extrapolation + budget.scale : ℚ) : ℝ) := by
  have localized := step evidence.anchor evidence.extrapolation
  have rescaled := step localized evidence.scale
  constructor
  · simpa only [Rat.cast_add] using localized
  · simpa only [Rat.cast_add] using rescaled

theorem Warranted.target_bound {path : Path} {budget : Budget} (evidence : Warranted path budget) :
    |path.discrepancy .target| ≤ (budget.total : ℝ) := by
  simpa only [Budget.total, Rat.cast_add] using step evidence.prefix_bounds.2 evidence.regime

#print axioms Warranted.prefix_bounds
#print axioms Warranted.target_bound

end GeoLean.Validation.DiscrepancyTransfer
