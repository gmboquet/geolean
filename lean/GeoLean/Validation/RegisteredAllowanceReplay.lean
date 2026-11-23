import GeoLean.Validation.RegisteredAllowanceOutcome

/-! Phased original replay for registered validation allowances. The host
authenticates the approval, independently selects the source identities,
and reads the released bodies only after preflight and outcome admission. -/
namespace GeoLean.Validation.RegisteredAllowanceOriginals

open GeoLean.Wire (Limits)
open SharedBiasOriginals (Document)

structure Intake where
  approved : Approval
  adoption : Document
  basis : Document
  evidence : List Document
  evaluation : Document

inductive IntakeFailure
  | adoption (reason : Failure)
  | evidence (reason : EvidenceFailure)
  | evaluation (reason : PlanFailure)
  deriving DecidableEq, Repr

/-- Check all prospective originals with no forecast or release body. -/
def prepare (raw : Intake) (limits : Limits) : Except IntakeFailure Prepared := do
  let adoption ← (freeze raw.approved raw.adoption limits).mapError .adoption
  let supported ← (reopenBasis adoption raw.basis raw.evidence).mapError .evidence
  let planned ← (checkEvaluationPlan supported raw.evaluation).mapError .evaluation
  return ⟨raw.approved, raw.adoption, limits, adoption, raw.basis, raw.evidence,
    supported, raw.evaluation, planned⟩

theorem Prepared.same_adopted_scope (checked : Prepared) :
    checked.adoption.decoded.val.criteria.scope = checked.planned.decoded.val.scope ∧
      checked.supported.decoded.val.criteria = checked.adoption.decoded.val.criteria :=
  ⟨checked.adoption.scope_matches.trans checked.planned.same_scope.1.symm, checked.supported.same_criteria⟩

#print axioms Prepared.same_adopted_scope

end GeoLean.Validation.RegisteredAllowanceOriginals
