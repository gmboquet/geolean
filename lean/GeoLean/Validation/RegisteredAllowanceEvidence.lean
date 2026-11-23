import GeoLean.Validation.RegisteredAllowanceOriginals

/-! Reopen the original evidentiary basis selected by the allowance
adoption. The verifier measures the supporting originals and authenticates
their asserted application. -/
namespace GeoLean.Validation.RegisteredAllowanceOriginals

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open RegisteredAllowanceCriteria (Scope Warrant Criteria)
open SharedBiasOriginals (Document Decoded ref?)

structure DecisionBasis where
  amount : ℚ
  rationale : SourceIndex

structure Basis where
  protocol : SourceIndex
  criteria : Criteria
  availableAt : ℕ
  tolerance : DecisionBasis
  threshold : DecisionBasis

private def decisionBasis? (value : Value) : Option DecisionBasis := do
  let fields ← Fields.object? ["amount", "rationale"] value
  return ⟨← Fields.field? fields "amount" >>= number?, ← ref? fields "rationale"⟩

def decodeBasis (value : Value) : Option Basis := do
  let fields ← Fields.object? ["format", "protocol", "scope", "available_at", "measurement", "discrepancy",
    "tolerance", "threshold"] value
  Fields.literal? "geolean-registered-validation-allowance-basis/1" (← Fields.field? fields "format")
  let scope ← Fields.field? fields "scope" >>= scope?
  let measurement ← Fields.field? fields "measurement" >>= radius?
  let discrepancy ← Fields.field? fields "discrepancy" >>= radius?
  let tolerance ← Fields.field? fields "tolerance" >>= decisionBasis?
  let threshold ← Fields.field? fields "threshold" >>= decisionBasis?
  return ⟨← ref? fields "protocol", ⟨scope, measurement, discrepancy, tolerance.amount, threshold.amount⟩,
     ← Fields.field? fields "available_at" >>= tick?, tolerance, threshold⟩

private def backing : Warrant → List SourceIndex
  | .deterministic original => [original]
  | .probabilistic law event marginal => [law, event, marginal]

/-- Ordered original role roster. A shared event or rationale may appear in
more than one role and must bind the same original wherever it appears. -/
def Basis.sources (basis : Basis) : List SourceIndex :=
  backing basis.criteria.measurement.warrant ++ backing basis.criteria.discrepancy.warrant ++
    [basis.tolerance.rationale, basis.threshold.rationale]

def originalsBind : List Document → List SourceIndex → Bool
  | [], [] => true
  | doc :: docs, pin :: pins => decide (doc.Binds pin) && originalsBind docs pins
  | _, _ => false

theorem originalsBind_pairwise {docs : List Document} {pins : List SourceIndex}
    (exact : originalsBind docs pins = true) : List.Forall₂ Document.Binds docs pins := by
  induction docs generalizing pins with
  | nil =>
    cases pins with
    | nil => exact .nil
    | cons _ _ => simp [originalsBind] at exact
  | cons doc docs ih =>
    cases pins with
    | nil => simp [originalsBind] at exact
    | cons pin pins =>
      simp only [originalsBind, Bool.and_eq_true, decide_eq_true_eq] at exact
      exact .cons exact.1 (ih exact.2)

structure Supported {selected : Approval} {original : Document} {limits : Limits}
    (adoption : Frozen selected original limits) (basis : Document) (evidence : List Document) where
  decoded : Decoded decodeBasis basis limits
  exact_basis : basis.Binds adoption.decoded.val.basis
  same_criteria : decoded.val.criteria = adoption.decoded.val.criteria
  same_protocol : decoded.val.protocol = selected.header.protocol
  available_before_adoption : decoded.val.availableAt ≤ selected.header.adoptedAt
  exact_evidence : originalsBind evidence decoded.val.sources = true

inductive EvidenceFailure
  | basisMismatch
  | basisRejected
  | wrongCriteria
  | lateEvidence
  | backingMismatch
  deriving DecidableEq, Repr

def reopenBasis {selected original limits} (adoption : Frozen selected original limits)
    (basis : Document) (evidence : List Document) :
    Except EvidenceFailure (Supported adoption basis evidence) := do
  let bound ← if exact : basis.Binds adoption.decoded.val.basis
    then pure (PLift.up exact) else throw .basisMismatch
  let decoded : Decoded decodeBasis basis limits ←
    match exact : Fields.decodeBytes decodeBasis basis.contents limits with
    | none => .error .basisRejected
    | some review => .ok ⟨review, exact⟩
  let same ← if exact : decoded.val.criteria = adoption.decoded.val.criteria ∧
      decoded.val.protocol = selected.header.protocol
    then pure (PLift.up exact) else throw .wrongCriteria
  let available ← if exact : decoded.val.availableAt ≤ selected.header.adoptedAt
    then pure (PLift.up exact) else throw .lateEvidence
  let originals ← if exact : originalsBind evidence decoded.val.sources = true
    then pure (PLift.up exact) else throw .backingMismatch
  return ⟨decoded, bound.down, same.down.1, same.down.2, available.down, originals.down⟩

#print axioms originalsBind_pairwise

end GeoLean.Validation.RegisteredAllowanceOriginals
