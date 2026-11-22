import GeoLean.Wire.Scientific.Claims.ClaimCompleteness

namespace GeoLean.StatementSyntaxFuelFixture

open GeoLean.Wire GeoLean.Scientific GeoLean.Scientific.Claims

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

#print axioms nested_statement_height
#print axioms exact_fuel_accepts_original
#print axioms insufficient_fuel_refused
#print axioms duplicate_context_information_refused
#print axioms tight_original_byte_limit_refused

end GeoLean.StatementSyntaxFuelFixture
