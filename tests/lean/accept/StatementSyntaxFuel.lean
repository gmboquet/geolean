import GeoLean.Wire.Scientific.Claims.PropositionElaboration

namespace GeoLean.StatementSyntaxFuelFixture

open GeoLean.Wire GeoLean.Scientific GeoLean.Scientific.Claims GeoLean.Scientific.Objects

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList

private def original := include_str "../../fixtures/w38-a01-statement-fuel/original-statement.json"

private def statement : StatementData := ⟨[⟨.nat, [.publicData]⟩],
  .universal ⟨.bool, [.observed "gate"]⟩ (.conjunction [.truth, .implication .falsity .truth])⟩

private def limits : Limits := {bytes := 512, depth := 16, nodes := 64}

private theorem original_value : parseBytes (bytes original) limits = .ok (statementValue statement) := rfl

theorem nested_statement_height : statement.proposition.height = 3 := by
  simp [statement, RawProposition.height]

theorem exact_fuel_accepts_original :
    Fields.decodeBytes (decodeStatement 4) (bytes original) limits = some statement := by
  obtain ⟨grammar, admissible⟩ := Grammar.decoder_sound _ _ _ original_value
  apply decodeStatementBytes_exact.mpr
  refine ⟨grammar, admissible, by decide +kernel, ?_⟩
  rw [nested_statement_height]
  decide

private def duplicateInformation :=
  r#"{"context":[{"information":["Public","Public"],"type":{"tag":"nat"}}],"proposition":{"binder":{"information":["Observed:gate"],"type":{"tag":"bool"}},"body":{"items":[{"tag":"true"},{"conclusion":{"tag":"true"},"premise":{"tag":"false"},"tag":"implies"}],"tag":"and"},"tag":"forall"}}"#

theorem insufficient_fuel_refused :
    (Fields.decodeBytes (decodeStatement 3) (bytes original) limits).isNone = true := by decide +kernel

theorem duplicate_context_information_refused :
    (Fields.decodeBytes (decodeStatement 4) (bytes duplicateInformation) limits).isNone = true := by decide +kernel

theorem tight_original_byte_limit_refused :
    (Fields.decodeBytes (decodeStatement 4) (bytes original) {limits with bytes := 128}).isNone = true :=
  by decide +kernel

private theorem nested_statement_logical : LogicalProposition statement.proposition := by
  apply LogicalProposition.universal
  apply LogicalProposition.conjunction
  intro p member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact .truth
  · exact .implication .falsity .truth

theorem exact_fuel_elaborates_original :
    (elaborateProposition 4 [] statement.context statement.proposition).isSome = true := by
  apply (elaborateLogical_exact nested_statement_logical).mpr
  refine ⟨by decide +kernel, ?_⟩
  rw [nested_statement_height]
  decide

theorem insufficient_elaboration_fuel_refused :
    (elaborateProposition 3 [] statement.context statement.proposition).isSome = false := by
  cases accepted : (elaborateProposition 3 [] statement.context statement.proposition).isSome with
  | false => rfl
  | true =>
    have enough := ((elaborateLogical_exact nested_statement_logical).mp accepted).2
    rw [nested_statement_height] at enough
    omega

private def graphEntry : Graph.Entry :=
  ⟨"sha256:66f1e72ce7246d50b095b470cf5798de22cd6eddbc88bfe7b8b6c84677686975", ⟨"statement", "0.2", statementValue statement⟩⟩

private def graphReference : TypedRef "statement" :=
  ⟨Graph.entryRef graphEntry, by decide +kernel, rfl⟩

private def changedReference : TypedRef "statement" :=
  ⟨{ graphReference.raw with digest := "sha256:06f1e72ce7246d50b095b470cf5798de22cd6eddbc88bfe7b8b6c84677686975" }, by decide +kernel, rfl⟩

theorem statement_graph_preimage_matches_original :
    (Graph.hashRequest graphEntry).preimage =
      Canonical.hashPreimage (bytes ("{\"kind\":\"statement\",\"payload\":" ++ original ++ ",\"schema_version\":\"0.2\"}")) := by
  decide +kernel

theorem referenced_statement_accepts_exact_fuel :
    (elaborateStatement 4 [graphEntry] graphReference).map
      (fun result => (result.source.entry, result.source.data)) = some (graphEntry, statement) := by
  apply (elaborateStatement_logical_exact nested_statement_logical).mpr
  refine ⟨Graph.resolve_complete (by decide +kernel) (by simp) rfl, rfl, by decide +kernel, ?_⟩
  rw [nested_statement_height]
  decide

theorem referenced_statement_refuses_short_fuel :
    (elaborateStatement 3 [graphEntry] graphReference).isNone = true := by decide +kernel

theorem referenced_statement_refuses_changed_digest :
    (elaborateStatement 4 [graphEntry] changedReference).isNone = true := by decide +kernel

private def positiveSelection := include_str "../../fixtures/w38-a01-statement-fuel/positive-selection.json"

private def readSelection? (value : Value) : Option Nat := do
  let fields ← Fields.object? ["format", "schema_version", "source_sha256", "graph_sha256",
    "syntax_fuel", "byte_limit", "depth_limit", "node_limit"] value
  Fields.literal? "geolean-statement-fuel-replay/1" (← fields.lookup "format")
  Fields.literal? "0.2" (← fields.lookup "schema_version")
  Fields.literal? "sha256:339a33ffd8f8cefb107cc7a873867dde48775a304fd64cc0a03c99e679fdd115"
    (← fields.lookup "source_sha256")
  Fields.literal? graphReference.raw.digest (← fields.lookup "graph_sha256")
  guard ((fields.lookup "byte_limit" >>= Fields.natural? 512) = some limits.bytes ∧
    (fields.lookup "depth_limit" >>= Fields.natural? 16) = some limits.depth ∧
    (fields.lookup "node_limit" >>= Fields.natural? 64) = some limits.nodes)
  fields.lookup "syntax_fuel" >>= Fields.natural? 64

private def replaySelection (selection : String) : Option StatementData := do
  let fuel ← Fields.decodeBytes readSelection? (bytes selection) limits
  Fields.decodeBytes (decodeStatement fuel) (bytes original) limits

#guard Fields.decodeBytes readSelection? (bytes positiveSelection) limits == some 4
#guard (replaySelection positiveSelection).any (fun decoded =>
  Canonical.valueEq (statementValue decoded) (statementValue statement))

theorem selected_original_statement :
    Fields.decodeBytes (decodeStatement 4) (bytes original) limits = some statement := by
  simpa only [nested_statement_height, show 3 < 4 by decide, if_true] using
    decodeStatementBytes_replay_fuel_exact exact_fuel_accepts_original 4

private def negativeSelection := include_str "../../fixtures/w38-a01-statement-fuel/negative-selection.json"

#guard Fields.decodeBytes readSelection? (bytes negativeSelection) limits == some 3
#guard (replaySelection negativeSelection).isNone

theorem selected_short_fuel_refuses_original :
    Fields.decodeBytes (decodeStatement 3) (bytes original) limits = none := by
  simpa only [nested_statement_height, Nat.lt_irrefl, if_false] using
    decodeStatementBytes_replay_fuel_exact exact_fuel_accepts_original 3

#print axioms nested_statement_height
#print axioms exact_fuel_accepts_original
#print axioms insufficient_fuel_refused
#print axioms duplicate_context_information_refused
#print axioms tight_original_byte_limit_refused
#print axioms exact_fuel_elaborates_original
#print axioms insufficient_elaboration_fuel_refused

#print axioms statement_graph_preimage_matches_original
#print axioms referenced_statement_accepts_exact_fuel
#print axioms referenced_statement_refuses_short_fuel
#print axioms referenced_statement_refuses_changed_digest
#print axioms selected_original_statement
#print axioms selected_short_fuel_refuses_original

end GeoLean.StatementSyntaxFuelFixture
