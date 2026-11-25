import GeoLean.Proof.ScientificChainReplay

namespace GeoLean.Proof.ScientificChainSource

open GeoLean.Wire
open GeoLean.Wire.Graph (digestSyntax)
open GeoLean.Proof.ControlledStudyOriginals (Hasher)

/-- Any accepted dependency projection preserves the hash of the physical
    support selected by the source, without reducing the other branch encodings. -/
theorem physics_of_dependency_projection {hash : Hasher} {limits : Limits}
    {value : Value} {measured : SupportDigests} {edges : List Dependency}
    (accepted : dependencyProjection? hash limits value = some (measured, edges)) :
    (supportingDocuments? value).map (fun docs => hash (Canonical.candidate docs.physics)) =
      some measured.physics := by
  unfold dependencyProjection? at accepted
  obtain ⟨fields, fieldsOk, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨docs, docsOk, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨actual, actualOk, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨rawEdges, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  have sameDigests : actual = measured := by
    cases rawEdges <;> simp at rest
    next =>
      obtain ⟨_, success⟩ := rest
      obtain ⟨_, _, result⟩ := Option.bind_eq_some_iff.mp success
      exact congrArg Prod.fst (Option.some.inj result)
  obtain ⟨physics, hp, tail⟩ := Option.bind_eq_some_iff.mp actualOk
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_, _, components⟩ := Option.bind_eq_some_iff.mp tail
  have samePhysics := congrArg SupportDigests.physics (Option.some.inj components)
  change physics = actual.physics at samePhysics
  change (Canonical.canonicalEncode docs.physics limits).toOption.bind _ = some physics at hp
  obtain ⟨bytes, encoded, parsed⟩ := Option.bind_eq_some_iff.mp hp
  have encoding : Canonical.canonicalEncode docs.physics limits = .ok bytes := by
    cases result : Canonical.canonicalEncode docs.physics limits with
    | error error => simp [result, Except.toOption] at encoded
    | ok output => simpa [result, Except.toOption] using encoded
  have chosenBytes := (Canonical.canonicalEncode_sound encoding).1
  change (if (hash bytes).isEmpty then none else some (hash bytes)).bind
    (fun text => if digestSyntax text then some text else none) = some physics at parsed
  have pinned : hash bytes = physics := by
    by_cases empty : (hash bytes).isEmpty = true
    · simp [empty] at parsed
    · by_cases wellFormed : digestSyntax (hash bytes) = true
      · simpa [empty, wellFormed] using parsed
      · simp [empty, wellFormed] at parsed
  have supporting : supportingDocuments? value = some docs := by
    unfold supportingDocuments?
    rw [fieldsOk]
    exact docsOk
  rw [supporting, Option.map_some]
  exact congrArg some ((congrArg hash chosenBytes).symm.trans
    (pinned.trans (samePhysics.trans (congrArg SupportDigests.physics sameDigests))))

end GeoLean.Proof.ScientificChainSource

namespace GeoLean.Proof.ScientificChainReplay

open GeoLean.Wire
open GeoLean.Proof.ControlledStudyOriginals (Hasher)
open GeoLean.Proof.ScientificChainSource
open GeoLean.Proof.ScientificChainMeasurements (Originals)

/-- A physics original with a different hash cannot produce a replay witness.
    Document determinism ties any accepted dependency projection to the same
    source value independently of evaluation of the other scientific branches. -/
theorem refuses_physics_hash_conflict {hash : Hasher} {selected : String}
    {source request physics : List UInt8} {originals : Originals} {limits : Limits}
    {bits : Nat} {value : Value} {expectedDigest : String}
    (sourceGrammar : Grammar.ByteDocument source value)
    (projected : (supportingDocuments? value).map
      (fun docs => hash (Canonical.candidate docs.physics)) = some expectedDigest)
    (conflict : hash physics ≠ expectedDigest) :
    replay hash selected source request physics originals limits bits = none := by
  cases replay hash selected source request physics originals limits bits with
  | none => rfl
  | some result =>
    obtain ⟨document, originalGrammar, _, originalDependency⟩ :=
      Fields.decodeBytes_sound result.assessment.dependencies.original
    have sameDocument := Grammar.byte_document_value_deterministic originalGrammar sourceGrammar
    rw [sameDocument] at originalDependency
    have fromSource := physics_of_dependency_projection originalDependency
    have selectedDigest := Option.some.inj (fromSource.symm.trans projected)
    exact False.elim (conflict (result.physicsPin.2.2.trans selectedDigest))

#print axioms GeoLean.Proof.ScientificChainSource.physics_of_dependency_projection
#print axioms refuses_physics_hash_conflict

end GeoLean.Proof.ScientificChainReplay
