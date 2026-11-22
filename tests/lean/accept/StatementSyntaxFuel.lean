import GeoLean.Wire.Scientific.Claims.PropositionElaboration

namespace GeoLean.StatementSyntaxFuelFixture

open GeoLean.Wire GeoLean.Scientific GeoLean.Scientific.Claims GeoLean.Scientific.Objects

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList

private def original :=
  r#"{"context":[{"information":["Public"],"type":{"tag":"nat"}}],"proposition":{"binder":{"information":["Observed:gate"],"type":{"tag":"bool"}},"body":{"items":[{"tag":"true"},{"conclusion":{"tag":"true"},"premise":{"tag":"false"},"tag":"implies"}],"tag":"and"},"tag":"forall"}}"#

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

end GeoLean.StatementSyntaxFuelFixture
