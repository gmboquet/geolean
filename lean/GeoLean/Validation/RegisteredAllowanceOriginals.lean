import GeoLean.Validation.RegisteredAllowanceRisk
import GeoLean.Validation.SharedBiasOriginals

/-! Preflight the original adopted allowance contract. The verifier provides
the independently authenticated approval and measured original. No
prediction or observation is needed to reconstruct the criterion. -/
namespace GeoLean.Validation.RegisteredAllowanceOriginals

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.DependentRiskSource (Declaration decodeDeclaration)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open RegisteredAllowanceCriteria (Scope Warrant Radius Criteria)
open SharedBiasOriginals (Document Decoded ref?)

structure Header where
  protocol : SourceIndex
  evaluation : SourceIndex
  adoptedAt : ℕ
  opensAt : ℕ
  previous : Option SourceIndex
  deriving DecidableEq

structure Adoption where
  header : Header
  criteria : Criteria
  risk : Option Declaration
  basis : SourceIndex

/-- Exact approval values authenticated by the host before kernel preflight. -/
structure Approval where
  original : SourceIndex
  header : Header
  scope : Scope

abbrev number? := Fields.rational? 256
abbrev tick? := Fields.natural? (2 ^ 63 - 1)

def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["candidate", "quantity", "unit", "support", "clock", "partition"] value
  return ⟨← ref? fields "candidate", ← ref? fields "quantity", ← ref? fields "unit",
    ← ref? fields "support", ← ref? fields "clock", ← ref? fields "partition"⟩

private def optional? {α : Type} (decode : Value → Option α) : Value → Option (Option α)
  | .null => some none
  | value => (decode value).map some

private def header? (value : Value) : Option Header := do
  let fields ← Fields.object? ["protocol", "evaluation", "adopted_at", "opens_at", "previous"] value
  return ⟨← ref? fields "protocol", ← ref? fields "evaluation",
    ← Fields.field? fields "adopted_at" >>= tick?, ← Fields.field? fields "opens_at" >>= tick?,
    ← Fields.field? fields "previous" >>= optional? decodeSourceReference⟩

private def warrant? (warrant : Value) : Option Warrant := do
  let .object members := warrant | none
  let .string kind ← Fields.field? members "kind" | none
  match kind with
  | "deterministic-absolute-bound" => do
    let det ← Fields.object? ["kind", "original"] warrant
    return .deterministic (← ref? det "original")
  | "conditional-absolute-bound" => do
    let prob ← Fields.object? ["kind", "law", "failure_event", "marginal"] warrant
    return .probabilistic (← ref? prob "law") (← ref? prob "failure_event") (← ref? prob "marginal")
  | _ => none

def radius? (value : Value) : Option Radius := do
  let fields ← Fields.object? ["amount", "warrant"] value
  return ⟨← Fields.field? fields "amount" >>= number?, ← Fields.field? fields "warrant" >>= warrant?⟩

def decodeAdoption (value : Value) : Option Adoption := do
  let fields ← Fields.object? ["format", "header", "scope", "measurement", "discrepancy",
    "tolerance", "threshold", "joint_risk", "basis"] value
  Fields.literal? "geolean-registered-validation-allowances/1" (← Fields.field? fields "format")
  let header ← Fields.field? fields "header" >>= header?
  let scope ← Fields.field? fields "scope" >>= scope?
  let measurement ← Fields.field? fields "measurement" >>= radius?
  let discrepancy ← Fields.field? fields "discrepancy" >>= radius?
  let tolerance ← Fields.field? fields "tolerance" >>= number?
  let threshold ← Fields.field? fields "threshold" >>= number?
  let risk ← Fields.field? fields "joint_risk" >>= optional? decodeDeclaration
  return ⟨header, ⟨scope, measurement, discrepancy, tolerance, threshold⟩, risk, ← ref? fields "basis"⟩

structure Frozen (selected : Approval) (original : Document) (limits : Limits) where
  decoded : Decoded decodeAdoption original limits
  exact_original : original.Binds selected.original
  header_matches : decoded.val.header = selected.header
  scope_matches : decoded.val.criteria.scope = selected.scope
  frozen_before_evaluation : selected.header.adoptedAt < selected.header.opensAt
  distinct_evaluation : selected.original.digest ≠ selected.header.evaluation.digest
  nonnegative : decoded.val.criteria.Valid
  risk_bound : decoded.val.criteria.RiskValid decoded.val.risk

inductive Failure
  | originalMismatch
  | adoptionRejected
  | approvalMismatch
  | chronologyRejected
  | evaluationAlias
  | negativeCriterion
  | riskRejected
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def freeze (selected : Approval) (original : Document) (limits : Limits) :
    Except Failure (Frozen selected original limits) := do
  let originalBound ← require (original.Binds selected.original) .originalMismatch
  let decoded : Decoded decodeAdoption original limits ←
    match exact : Fields.decodeBytes decodeAdoption original.contents limits with
    | none => .error .adoptionRejected
    | some adoption => .ok ⟨adoption, exact⟩
  let approved ← require (decoded.val.header = selected.header ∧ decoded.val.criteria.scope = selected.scope)
    .approvalMismatch
  let chronological ← require (selected.header.adoptedAt < selected.header.opensAt) .chronologyRejected
  let independent ← require (selected.original.digest ≠ selected.header.evaluation.digest) .evaluationAlias
  let nonnegative ← require decoded.val.criteria.Valid .negativeCriterion
  let risk ← require (decoded.val.criteria.RiskValid decoded.val.risk) .riskRejected
  return ⟨decoded, originalBound.down, approved.down.1, approved.down.2, chronological.down,
    independent.down, nonnegative.down, risk.down⟩

/-- Any successful preflight over the same original bytes uses the same
criterion. A supplied numeric override has no input position. -/
theorem Frozen.criteria_unique {first second : Approval} {left right : Document} {limits : Limits}
    (old : Frozen first left limits) (replacement : Frozen second right limits)
    (same : left.contents = right.contents) :
    old.decoded.val.criteria = replacement.decoded.val.criteria := by
  have decoded : some old.decoded.val = some replacement.decoded.val :=
    old.decoded.property.symm.trans ((congrArg (fun bytes => Fields.decodeBytes decodeAdoption bytes limits) same).trans
      replacement.decoded.property)
  exact congrArg Adoption.criteria (Option.some.inj decoded)

#print axioms Frozen.criteria_unique

end GeoLean.Validation.RegisteredAllowanceOriginals
