import GeoLean.Validation.RegisteredAllowanceEvaluation

/-! A revised allowance criterion starts a new evaluation. The checked
lineage retains the earlier original attempts and their exposed groups. -/
namespace GeoLean.Validation.RegisteredAllowanceOriginals

open GeoLean.General (SourceIndex)
open GeoLean.Wire (Limits)
open SharedBiasOriginals (Document)

structure Prepared where
  selected : Approval
  original : Document
  limits : Limits
  adoption : Frozen selected original limits
  basis : Document
  evidence : List Document
  supported : Supported adoption basis evidence
  evaluation : Document
  planned : Planned supported evaluation

def Prepared.identities (attempt : Prepared) : List String :=
  [attempt.selected.original.digest, attempt.selected.header.evaluation.digest]

def Prepared.exposure (attempt : Prepared) : List SourceIndex :=
  attempt.planned.decoded.val.heldOutGroups ++ attempt.planned.decoded.val.fittingGroups

structure RevisionConditions (current previous : Prepared) (earlier : List Prepared) where
  previous_matches : current.selected.header.previous = some previous.selected.original
  same_clock : current.selected.scope.clock = previous.selected.scope.clock
  later : previous.selected.header.adoptedAt < current.selected.header.adoptedAt
  new_identities : current.identities.all
    (fun name => !((previous :: earlier).flatMap Prepared.identities).contains name) = true
  new_groups : groupsDisjoint current.planned.decoded.val.heldOutGroups
    ((previous :: earlier).flatMap Prepared.exposure) = true

inductive Lineage : Prepared → List Prepared → Type
  | initial (attempt : Prepared) (first : attempt.selected.header.previous = none) :
      Lineage attempt []
  | revised {previous : Prepared} {earlier : List Prepared} (history : Lineage previous earlier)
      (current : Prepared) (checked : RevisionConditions current previous earlier) :
      Lineage current (previous :: earlier)

inductive RevisionFailure
  | unexpectedPredecessor
  | predecessorMismatch
  | revisionClockMismatch
  | originalReused
  | exposedGroup
  deriving DecidableEq, Repr

def beginLineage (attempt : Prepared) : Except RevisionFailure (Lineage attempt []) :=
  if first : attempt.selected.header.previous = none
    then .ok (.initial attempt first) else .error .unexpectedPredecessor

def extendLineage {previous earlier} (history : Lineage previous earlier) (current : Prepared) :
    Except RevisionFailure (Lineage current (previous :: earlier)) := do
  let predecessor ← if exact : current.selected.header.previous = some previous.selected.original
    then pure (PLift.up exact) else throw .predecessorMismatch
  let clock ← if exact : current.selected.scope.clock = previous.selected.scope.clock ∧
      previous.selected.header.adoptedAt < current.selected.header.adoptedAt
    then pure (PLift.up exact) else throw .revisionClockMismatch
  let originals ← if exact : current.identities.all
      (fun name => !((previous :: earlier).flatMap Prepared.identities).contains name) = true
    then pure (PLift.up exact) else throw .originalReused
  let groups ← if exact : groupsDisjoint current.planned.decoded.val.heldOutGroups
      ((previous :: earlier).flatMap Prepared.exposure) = true
    then pure (PLift.up exact) else throw .exposedGroup
  return .revised history current ⟨predecessor.down, clock.down.1, clock.down.2, originals.down, groups.down⟩

theorem Lineage.separate_evaluation {current : Prepared} {past : List Prepared} (lineage : Lineage current past) :
    List.Disjoint (current.planned.decoded.val.heldOutGroups.map SourceIndex.digest)
      ((past.flatMap Prepared.exposure).map SourceIndex.digest) := by
  cases lineage with
  | initial => simp
  | revised _ _ checked => exact groupsDisjoint_sound checked.new_groups

#print axioms Lineage.separate_evaluation

end GeoLean.Validation.RegisteredAllowanceOriginals
