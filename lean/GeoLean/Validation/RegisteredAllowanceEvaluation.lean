import GeoLean.Validation.RegisteredAllowanceEvidence
import GeoLean.Statistics.StatisticalProgramReplay

/-! Prospective evaluation for a registered allowance criterion. The
registered group identities represent physical dependence as selected by
the reviewer. The kernel checks the recorded exclusion by those identities. -/
namespace GeoLean.Validation.RegisteredAllowanceOriginals

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open RegisteredAllowanceCriteria (Scope)
open SharedBiasOriginals (Document Decoded ref?)

def groupsDisjoint (first second : List SourceIndex) : Bool :=
  (first.map SourceIndex.digest).all (fun name => !(second.map SourceIndex.digest).contains name)

theorem groupsDisjoint_sound {first second : List SourceIndex}
    (checked : groupsDisjoint first second = true) :
    List.Disjoint (first.map SourceIndex.digest) (second.map SourceIndex.digest) := by
  apply List.disjoint_left.mpr
  intro digest present reused
  have exclusion := List.all_eq_true.mp checked digest present
  change (!(second.map SourceIndex.digest).contains digest) = true at exclusion
  rw [List.contains_iff_mem.mpr reused] at exclusion
  contradiction

structure EvaluationPlan where
  protocol : SourceIndex
  scope : Scope
  registeredAt : ℕ
  fittingGroups : List SourceIndex
  heldOutGroups : List SourceIndex

def EvaluationPlan.Valid (plan : EvaluationPlan) : Prop :=
  plan.heldOutGroups ≠ [] ∧ (plan.heldOutGroups.map SourceIndex.digest).Nodup ∧
    (plan.fittingGroups.map SourceIndex.digest).Nodup ∧
    groupsDisjoint plan.heldOutGroups plan.fittingGroups = true

instance (plan : EvaluationPlan) : Decidable plan.Valid := by
  unfold EvaluationPlan.Valid
  infer_instance

def decodeEvaluationPlan (value : Value) : Option EvaluationPlan := do
  let fields ← Fields.object? ["format", "protocol", "scope", "registered_at", "fitting_groups",
    "held_out_groups"] value
  Fields.literal? "geolean-registered-validation-evaluation/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "protocol", ← Fields.field? fields "scope" >>= scope?,
    ← Fields.field? fields "registered_at" >>= tick?,
    ← Fields.field? fields "fitting_groups" >>= Fields.array? decodeSourceReference,
    ← Fields.field? fields "held_out_groups" >>= Fields.array? decodeSourceReference⟩

structure Planned {selected : Approval} {original : Document} {limits : Limits}
    {adoption : Frozen selected original limits} {basis : Document} {evidence : List Document}
    (supported : Supported adoption basis evidence) (plan : Document) where
  decoded : Decoded decodeEvaluationPlan plan limits
  exact_plan : plan.Binds selected.header.evaluation
  same_scope : decoded.val.scope = selected.scope ∧ decoded.val.protocol = selected.header.protocol
  before_adoption : decoded.val.registeredAt ≤ selected.header.adoptedAt
  held_out : decoded.val.Valid

inductive PlanFailure
  | planMismatch
  | planRejected
  | wrongScope
  | latePlan
  | groupRejected
  deriving DecidableEq, Repr

def checkEvaluationPlan {selected original limits} {adoption : Frozen selected original limits}
    {basis evidence} (supported : Supported adoption basis evidence) (plan : Document) :
    Except PlanFailure (Planned supported plan) := do
  let bound ← if exact : plan.Binds selected.header.evaluation
    then pure (PLift.up exact) else throw .planMismatch
  let decoded ← (match exact : Fields.decodeBytes decodeEvaluationPlan plan.contents limits with
    | none => .error .planRejected
    | some registered => .ok ⟨registered, exact⟩ : Except PlanFailure (Decoded decodeEvaluationPlan plan limits))
  let scope ← if exact : decoded.val.scope = selected.scope ∧ decoded.val.protocol = selected.header.protocol
    then pure (PLift.up exact) else throw .wrongScope
  let clock ← if exact : decoded.val.registeredAt ≤ selected.header.adoptedAt
    then pure (PLift.up exact) else throw .latePlan
  let groups ← if exact : decoded.val.Valid
    then pure (PLift.up exact) else throw .groupRejected
  return ⟨decoded, bound.down, scope.down, clock.down, groups.down⟩

theorem Planned.excluded_fitting_groups {selected original limits} {adoption : Frozen selected original limits}
    {basis evidence} {supported : Supported adoption basis evidence} {plan}
    (checked : Planned supported plan) :
    List.Disjoint (checked.decoded.val.heldOutGroups.map SourceIndex.digest)
      (checked.decoded.val.fittingGroups.map SourceIndex.digest) :=
  groupsDisjoint_sound checked.held_out.2.2.2

#print axioms groupsDisjoint_sound
#print axioms Planned.excluded_fitting_groups

end GeoLean.Validation.RegisteredAllowanceOriginals
