import GeoLean.Wire.Scientific.TermWire

namespace GeoLean.TermWireRegistryFixture

open GeoLean.Scientific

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

#print axioms arithmetic_types
#print axioms dimension_arithmetic_types
#print axioms comparison_type
#print axioms conditional_type_and_effects
#print axioms larger_fuel_preserves_checked_conditional

end GeoLean.TermWireRegistryFixture
