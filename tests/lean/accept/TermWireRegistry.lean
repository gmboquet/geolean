import GeoLean.Wire.Scientific.TermWire
import GeoLean.Wire.Fields

namespace GeoLean.TermWireRegistryFixture

open GeoLean.Scientific
open GeoLean.Wire

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def length : Dimension := ⟨[1, 0, 0, 0, 0, 0, 0], by decide⟩
private def lengthSquared : Dimension := ⟨[2, 0, 0, 0, 0, 0, 0], by decide⟩

private def literal (value : String) (unit : Dimension) : Json :=
  .object [("tag", .string "literal"), ("unit", dimensionValue unit), ("value", .string value)]

private def operands : List Json := [literal "2/1" length, literal "1/1" length]

private def inferredType (symbol : String) : Option Ty :=
  (decodeTerm 2 [] (callValue symbol operands)).map TypedWire.type

theorem arithmetic_types : inferredType "q.add/v1" = some (.quantity length) ∧
    inferredType "q.sub/v1" = some (.quantity length) := by decide +kernel

theorem dimension_arithmetic_types : inferredType "q.mul/v1" = some (.quantity lengthSquared) ∧
    inferredType "q.div/v1" = some (.quantity dimensionless) := by decide +kernel

theorem comparison_type : inferredType "q.le/v1" = some .bool := by decide +kernel

private def variableWire (index : Nat) : Json :=
  .object [("index", .integer (Int.ofNat index)), ("tag", .string "var")]

private def branchContext : Context := [
  ⟨.bool, [.observed "selection"]⟩,
  ⟨.quantity length, [.calibration "scale"]⟩,
  ⟨.quantity length, [.latent "value"]⟩]

private def branch : Json := callValue "if/v1" [variableWire 0, variableWire 1, variableWire 2]

theorem conditional_type_and_effects :
    (decodeTerm 2 branchContext branch).map (fun result => (result.type, result.term.effects)) =
      some (.quantity length, [.observed "selection", .calibration "scale", .latent "value"]) := by decide +kernel

theorem larger_fuel_preserves_checked_conditional {result : TypedWire branchContext branch}
    (accepted : decodeTerm 2 branchContext branch = some result) :
    decodeTerm 32 branchContext branch = some result :=
  decodeTerm_increase_fuel accepted (by decide)

private structure SelectedFixture where
  context : Context
  term : Json
  initialFuel : Nat
  replayFuel : Nat

private def fixtureValue? (value : Json) : Option SelectedFixture := do
  let fields ← Fields.object? ["format", "schema_version", "initial_fuel", "replay_fuel", "context", "term"] value
  Fields.literal? "geolean-registered-term-fixture/1" (← fields.lookup "format")
  Fields.literal? "0.2" (← fields.lookup "schema_version")
  return ⟨← fields.lookup "context" >>= Fields.array? decodeBinder, ← fields.lookup "term",
    ← fields.lookup "initial_fuel" >>= Fields.natural? 32,
    ← fields.lookup "replay_fuel" >>= Fields.natural? 32⟩

private def fixture? (original : String) : Option SelectedFixture :=
  Fields.decodeBytes fixtureValue? original.toUTF8.data.toList ⟨1024, 16, 128, 256⟩

private def checkedTypeAndEffects (selected : SelectedFixture) (fuel : Nat) : Option (Ty × List Source) :=
  (decodeTerm fuel selected.context selected.term).map (fun result => (result.type, result.term.effects))

private def selectedPositive :=
  include_str "../../fixtures/w04-a01-registered-term/positive.json"

#guard (fixture? selectedPositive).any (fun selected =>
  selected.initialFuel == 2 && selected.replayFuel == 32 &&
  Canonical.valueEq (.array (selected.context.map binderValue)) (.array (branchContext.map binderValue)) &&
  Canonical.valueEq selected.term branch &&
  decide (checkedTypeAndEffects selected selected.initialFuel =
      some (.quantity length, [.observed "selection", .calibration "scale", .latent "value"]) ∧
    checkedTypeAndEffects selected selected.replayFuel = checkedTypeAndEffects selected selected.initialFuel))

private def selectedNegative :=
  include_str "../../fixtures/w04-a01-registered-term/negative.json"

private def unregisteredBranch : Json :=
  callValue "if/v2" [variableWire 0, variableWire 1, variableWire 2]

#guard (fixture? selectedNegative).any (fun selected =>
  selected.initialFuel == 2 && selected.replayFuel == 32 &&
  Canonical.valueEq (.array (selected.context.map binderValue)) (.array (branchContext.map binderValue)) &&
  Canonical.valueEq selected.term unregisteredBranch &&
  (checkedTypeAndEffects selected selected.initialFuel).isNone &&
  (checkedTypeAndEffects selected selected.replayFuel).isNone)

theorem unknown_conditional_version_refused (fuel : Nat) :
    decodeTerm fuel branchContext unregisteredBranch = none := by
  apply decodeTerm_unknown_call
  rintro (version | ⟨operator, version⟩)
  · exact (by decide : ("if/v2" : String) ≠ "if/v1") version
  · cases operator <;> simp [Binary.symbol] at version

#print axioms arithmetic_types
#print axioms dimension_arithmetic_types
#print axioms comparison_type
#print axioms conditional_type_and_effects
#print axioms larger_fuel_preserves_checked_conditional
#print axioms unknown_conditional_version_refused

end GeoLean.TermWireRegistryFixture
