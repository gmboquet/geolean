import GeoLean.Language.V1.QubitClaims
import GeoLean.Statistics.JointProxyInference

/-! Complete ordered shot accounting for ideal instrument comparisons.
An empirical fraction carries neither an IID premise nor device authority. -/
namespace GeoLean.Statistics.FrontierQubitShots

open GeoLean.General (SourceIndex)
open GeoLean.Language.V1.QubitClaims (Scope)
open GeoLean.Statistics.JointProxyInference (Band)

inductive Design where
  | fresh
  | reused
  deriving DecidableEq, Repr

structure Slot where
  original : SourceIndex
  preparation : SourceIndex
  deriving DecidableEq, Repr

inductive Outcome where
  | selected (answer : Bool) (measurement : SourceIndex)
  | rejected (event : SourceIndex)
  | unavailable (diagnostic : SourceIndex)
  deriving DecidableEq, Repr

structure Shot where
  original : SourceIndex
  slot : Slot
  outcome : Outcome
  deriving DecidableEq, Repr

structure Plan where
  preparationPolicy : SourceIndex
  design : Design
  slots : List Slot
  deriving DecidableEq, Repr

def Plan.preparations (plan : Plan) : List String :=
  plan.slots.map (fun slot => slot.preparation.digest)

def Plan.Valid (plan : Plan) : Prop :=
  plan.slots ≠ [] ∧ (plan.slots.map (fun slot => slot.original.digest)).Nodup ∧
    (plan.design = .fresh → plan.preparations.Nodup)

instance (plan : Plan) : Decidable plan.Valid := by
  unfold Plan.Valid
  infer_instance

private def Scope.Allows (scope : Scope) (outcome : Outcome) : Prop :=
  match scope, outcome with
  | .unconditional, .rejected _ => False
  | _, _ => True

private instance (scope : Scope) (outcome : Outcome) : Decidable (Scope.Allows scope outcome) := by
  cases scope <;> cases outcome <;> unfold Scope.Allows <;> infer_instance

def Aligned (plan : Plan) (scope : Scope) (shots : List Shot) : Prop :=
  shots.map Shot.slot = plan.slots ∧ (shots.map (fun shot => shot.original.digest)).Nodup ∧
    ∀ shot ∈ shots, Scope.Allows scope shot.outcome

instance (plan : Plan) (scope : Scope) (shots : List Shot) : Decidable (Aligned plan scope shots) := by
  unfold Aligned
  infer_instance

theorem Aligned.retains_all_slots {plan : Plan} {scope : Scope} {shots : List Shot}
    (checked : Aligned plan scope shots) : shots.length = plan.slots.length := by
  simpa only [List.length_map] using congrArg List.length checked.1

theorem Plan.fresh_has_distinct_preparation_ids {plan : Plan} (checked : plan.Valid)
    (fresh : plan.design = .fresh) : plan.preparations.Nodup :=
  checked.2.2 fresh

structure Counts where
  accepted : ℕ := 0
  rejected : ℕ := 0
  unavailable : ℕ := 0
  positive : ℕ := 0
  deriving DecidableEq, Repr

def Counts.total (counts : Counts) : ℕ :=
  counts.accepted + counts.rejected + counts.unavailable

private def Counts.add (event : Bool) (outcome : Outcome) (counts : Counts) : Counts :=
  match outcome with
  | .selected answer _ => {counts with
      accepted := counts.accepted + 1, positive := counts.positive + if answer = event then 1 else 0}
  | .rejected _ => {counts with rejected := counts.rejected + 1}
  | .unavailable _ => {counts with unavailable := counts.unavailable + 1}

def count (event : Bool) (shots : List Shot) : Counts :=
  shots.foldr (fun row counts => Counts.add event row.outcome counts) {}

theorem count_keeps_all_outcomes (event : Bool) (shots : List Shot) :
    (count event shots).total = shots.length ∧ (count event shots).positive ≤ (count event shots).accepted := by
  induction shots with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons shot remaining ih =>
    let previous := count event remaining
    have total : previous.accepted + previous.rejected + previous.unavailable = remaining.length := ih.1
    have positive : previous.positive ≤ previous.accepted := ih.2
    change (Counts.add event shot.outcome previous).total = remaining.length + 1 ∧
      (Counts.add event shot.outcome previous).positive ≤ (Counts.add event shot.outcome previous).accepted
    cases shot.outcome with
    | selected answer measurement =>
      by_cases same : answer = event <;>
        simp [Counts.add, Counts.total, same] <;> omega
    | rejected event =>
      simp only [Counts.add, Counts.total]
      omega
    | unavailable diagnostic =>
      simp only [Counts.add, Counts.total]
      omega

def Counts.acceptanceBand (counts : Counts) : Band :=
  ⟨(counts.accepted : ℚ) / counts.total, ((counts.accepted + counts.unavailable : ℕ) : ℚ) / counts.total⟩

def Counts.jointBand (counts : Counts) : Band :=
  ⟨(counts.positive : ℚ) / counts.total, ((counts.positive + counts.unavailable : ℕ) : ℚ) / counts.total⟩

def Counts.conditionalBand (counts : Counts) : Band :=
  let maximum := ((counts.accepted + counts.unavailable : ℕ) : ℚ)
  ⟨(counts.positive : ℚ) / maximum, ((counts.positive + counts.unavailable : ℕ) : ℚ) / maximum⟩

structure Rates where
  acceptance : Option Band
  outcome : Option Band
  deriving DecidableEq

def Counts.rates (counts : Counts) : Scope → Rates
  | .unconditional => ⟨none, some counts.jointBand⟩
  | .joint => ⟨some counts.acceptanceBand, some counts.jointBand⟩
  | .conditional => ⟨some counts.acceptanceBand, if counts.accepted = 0 then none else some counts.conditionalBand⟩

/-- A possible accounting of missing shots. The remaining missing shots were
rejected. This represents uncertainty about the retained finite denominator. -/
structure Completion (counts : Counts) where
  accepted : ℕ
  positive : ℕ
  within_unavailable : accepted ≤ counts.unavailable
  positive_within_accepted : positive ≤ accepted

theorem Completion.acceptance_and_joint_enclosed {counts : Counts} (completed : Completion counts) :
    counts.acceptanceBand.lower ≤ ((counts.accepted + completed.accepted : ℕ) : ℚ) / counts.total ∧
    ((counts.accepted + completed.accepted : ℕ) : ℚ) / counts.total ≤ counts.acceptanceBand.upper ∧
    counts.jointBand.lower ≤ ((counts.positive + completed.positive : ℕ) : ℚ) / counts.total ∧
    ((counts.positive + completed.positive : ℕ) : ℚ) / counts.total ≤ counts.jointBand.upper := by
  have total : (0 : ℚ) ≤ counts.total := by positivity
  refine ⟨div_le_div_of_nonneg_right ?_ total, div_le_div_of_nonneg_right ?_ total,
    div_le_div_of_nonneg_right ?_ total, div_le_div_of_nonneg_right ?_ total⟩
  · exact_mod_cast Nat.le_add_right counts.accepted completed.accepted
  · exact_mod_cast Nat.add_le_add_left completed.within_unavailable counts.accepted
  · exact_mod_cast Nat.le_add_right counts.positive completed.positive
  · exact_mod_cast Nat.add_le_add_left
      (completed.positive_within_accepted.trans completed.within_unavailable) counts.positive

theorem Completion.conditional_enclosed {counts : Counts} (completed : Completion counts)
    (nonempty : 0 < counts.accepted) (retained_positive : counts.positive ≤ counts.accepted) :
    counts.conditionalBand.lower ≤
      ((counts.positive + completed.positive : ℕ) : ℚ) / ((counts.accepted + completed.accepted : ℕ) : ℚ) ∧
    ((counts.positive + completed.positive : ℕ) : ℚ) / ((counts.accepted + completed.accepted : ℕ) : ℚ) ≤
      counts.conditionalBand.upper := by
  let accepted : ℚ := counts.accepted
  let positive : ℚ := counts.positive
  let unavailable : ℚ := counts.unavailable
  let newAccepted : ℚ := completed.accepted
  let newPositive : ℚ := completed.positive
  have acceptedPos : 0 < accepted := by dsimp [accepted]; exact_mod_cast nonempty
  have positiveLe : positive ≤ accepted := by dsimp [positive, accepted]; exact_mod_cast retained_positive
  have unavailableNonneg : 0 ≤ unavailable := by positivity
  have newAcceptedNonneg : 0 ≤ newAccepted := by positivity
  have newPositiveNonneg : 0 ≤ newPositive := by positivity
  have positiveNonneg : 0 ≤ positive := by positivity
  have newAcceptedLe : newAccepted ≤ unavailable := by dsimp [newAccepted, unavailable]; exact_mod_cast completed.within_unavailable
  have newPositiveLe : newPositive ≤ newAccepted := by dsimp [newPositive, newAccepted]; exact_mod_cast completed.positive_within_accepted
  have denominator : 0 < accepted + newAccepted := by linarith
  have maximum : 0 < accepted + unavailable := by linarith
  simp only [Counts.conditionalBand, Nat.cast_add]
  change positive / (accepted + unavailable) ≤ (positive + newPositive) / (accepted + newAccepted) ∧
    (positive + newPositive) / (accepted + newAccepted) ≤ (positive + unavailable) / (accepted + unavailable)
  constructor
  · apply (div_le_div_iff₀ maximum denominator).mpr
    nlinarith only [mul_nonneg positiveNonneg (sub_nonneg.mpr newAcceptedLe),
      mul_nonneg newPositiveNonneg maximum.le]
  · calc
      (positive + newPositive) / (accepted + newAccepted) ≤ (positive + newAccepted) / (accepted + newAccepted) :=
        div_le_div_of_nonneg_right (add_le_add_left newPositiveLe _) denominator.le
      _ ≤ (positive + unavailable) / (accepted + unavailable) := by
        apply (div_le_div_iff₀ denominator maximum).mpr
        nlinarith only [mul_nonneg (sub_nonneg.mpr positiveLe) (sub_nonneg.mpr newAcceptedLe)]

theorem Counts.empty_conditional_is_unresolved {counts : Counts} (empty : counts.accepted = 0) :
    (counts.rates .conditional).outcome = none := by
  simp [Counts.rates, empty]

#print axioms Aligned.retains_all_slots
#print axioms Plan.fresh_has_distinct_preparation_ids
#print axioms count_keeps_all_outcomes
#print axioms Completion.acceptance_and_joint_enclosed
#print axioms Completion.conditional_enclosed
#print axioms Counts.empty_conditional_is_unresolved

end GeoLean.Statistics.FrontierQubitShots
