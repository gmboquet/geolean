import GeoLean.Validation.AdoptedValidationSource
import GeoLean.General.ScientificTypes

/-! Exact scalar validation criteria. The two admitted radius types carry
different warrants. This arithmetic is interpreted on the registered support
and, for a probabilistic radius, conditional on the corresponding event. -/
namespace GeoLean.Validation.RegisteredAllowanceCriteria

open GeoLean.General (SourceIndex)
open AdoptedValidationSource (Band excessBand excessBand_sound)
open Set

structure Scope where
  candidate : SourceIndex
  quantity : SourceIndex
  unit : SourceIndex
  support : SourceIndex
  clock : SourceIndex
  partition : SourceIndex
  deriving DecidableEq

inductive Warrant where
  | deterministic (original : SourceIndex)
  | probabilistic (law failureEvent marginal : SourceIndex)
  deriving DecidableEq

structure Radius where
  amount : ℚ
  warrant : Warrant
  deriving DecidableEq

structure Criteria where
  scope : Scope
  measurement : Radius
  discrepancy : Radius
  tolerance : ℚ
  threshold : ℚ
  deriving DecidableEq

def Criteria.Valid (criteria : Criteria) : Prop :=
  0 ≤ criteria.measurement.amount ∧ 0 ≤ criteria.discrepancy.amount ∧
    0 ≤ criteria.tolerance ∧ 0 ≤ criteria.threshold

instance (criteria : Criteria) : Decidable criteria.Valid := by
  unfold Criteria.Valid
  infer_instance

def Criteria.allowance (criteria : Criteria) : ℚ :=
  criteria.measurement.amount + criteria.discrepancy.amount + criteria.tolerance

structure Observation where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper
  deriving DecidableEq

inductive Decision where
  | rejected
  | unresolved
  | within
  deriving DecidableEq, Repr

def Criteria.band (criteria : Criteria) (prediction : ℚ) (observation : Observation) : Band :=
  excessBand prediction criteria.allowance observation.lower observation.upper

def Criteria.decide (criteria : Criteria) (prediction : ℚ) : Option Observation → Decision
  | none => .unresolved
  | some observation =>
    let loHi := criteria.band prediction observation
    if criteria.threshold < loHi.1 then .rejected
    else if criteria.threshold < loHi.2 then .unresolved
    else .within

/-- The same adopted threshold is exceeded at every value in the released
interval whenever the scalar decision is rejected. -/
theorem Criteria.rejected_sound (criteria : Criteria) (prediction : ℚ)
    (observation : Observation) {actual : ℝ}
    (member : actual ∈ Icc (observation.lower : ℝ) (observation.upper : ℝ))
    (rejected : criteria.decide prediction (some observation) = .rejected) :
    (criteria.threshold : ℝ) < max (|actual - (prediction : ℝ)| - (criteria.allowance : ℝ)) 0 := by
  have above : criteria.threshold < (criteria.band prediction observation).1 := by
    by_contra! below
    simp [Criteria.decide, not_lt.mpr below] at rejected
    split at rejected <;> contradiction
  have aboveReal : (criteria.threshold : ℝ) < ((criteria.band prediction observation).1 : ℝ) := by
    exact_mod_cast above
  exact aboveReal.trans_le (excessBand_sound prediction criteria.allowance observation.lower
    observation.upper member).1

theorem Criteria.within_sound (criteria : Criteria) (prediction : ℚ)
    (observation : Observation) {actual : ℝ}
    (member : actual ∈ Icc (observation.lower : ℝ) (observation.upper : ℝ))
    (within : criteria.decide prediction (some observation) = .within) :
    max (|actual - (prediction : ℝ)| - (criteria.allowance : ℝ)) 0 ≤ (criteria.threshold : ℝ) := by
  have below : (criteria.band prediction observation).2 ≤ criteria.threshold := by
    by_contra! above
    simp [Criteria.decide, above] at within
    split at within <;> contradiction
  have belowReal : ((criteria.band prediction observation).2 : ℝ) ≤ (criteria.threshold : ℝ) := by
    exact_mod_cast below
  exact (excessBand_sound prediction criteria.allowance observation.lower observation.upper member).2.trans belowReal

#print axioms Criteria.rejected_sound
#print axioms Criteria.within_sound

end GeoLean.Validation.RegisteredAllowanceCriteria
