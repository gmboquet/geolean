import GeoLean.Wire.Scientific.TermWire

namespace GeoLean.TermWireRefusalsFixture

open GeoLean.Scientific

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def length : Dimension := ⟨[1, 0, 0, 0, 0, 0, 0], by decide⟩

private def literal (unit : Dimension) : Json :=
  .object [("tag", .string "literal"), ("unit", dimensionValue unit), ("value", .string "1/1")]

private def variableWire (index : Nat) : Json :=
  .object [("index", .integer (Int.ofNat index)), ("tag", .string "var")]

private def booleanWire (value : Bool) : Json :=
  .object [("tag", .string "bool"), ("value", .bool value)]

private def lengthOperands : List Json := [literal length, literal length]

theorem unknown_operator_refused :
    (decodeTerm 2 [] (callValue "q.unregistered/v1" lengthOperands)).isNone = true := by decide +kernel

theorem wrong_operator_version_refused :
    (decodeTerm 2 [] (callValue "q.add/v2" lengthOperands)).isNone = true := by decide +kernel

theorem missing_binder_refused : (decodeTerm 1 [] (variableWire 0)).isNone = true := by decide +kernel

theorem incompatible_dimensions_refused :
    (decodeTerm 2 [] (callValue "q.add/v1" [literal length, literal dimensionless])).isNone = true := by decide +kernel

theorem insufficient_fuel_refused :
    (decodeTerm 1 [] (callValue "q.add/v1" lengthOperands)).isNone = true := by decide +kernel

private def flowContext : Context := [
  ⟨.quantity dimensionless, [.latent "hidden"]⟩,
  ⟨.quantity dimensionless, [.publicData]⟩]

-- Each input selects the public arm and puts the latent source in the unused arm.
private def branchWithLatent (condition : Bool) : Json :=
  let arms := if condition then [variableWire 1, variableWire 0] else [variableWire 0, variableWire 1]
  callValue "if/v1" (booleanWire condition :: arms)

private theorem latent_effect_retained (condition : Bool) :
    (decodeTerm 2 flowContext (branchWithLatent condition)).map (fun term => term.term.effects) =
      some [.latent "hidden"] := by
  cases condition <;> decide +kernel

theorem dead_branch_effect_refused {condition : Bool} {term : TypedWire flowContext (branchWithLatent condition)}
    (decoded : decodeTerm 2 flowContext (branchWithLatent condition) = some term) :
    ¬ EffectBound term.term (fun source => source ≠ .latent "hidden") := by
  have retained := latent_effect_retained condition
  rw [decoded] at retained
  have effects : term.term.effects = [.latent "hidden"] := Option.some.inj retained
  intro allowed
  exact allowed (.latent "hidden") (by simp [effects]) rfl

#print axioms unknown_operator_refused
#print axioms wrong_operator_version_refused
#print axioms missing_binder_refused
#print axioms incompatible_dimensions_refused
#print axioms insufficient_fuel_refused
#print axioms dead_branch_effect_refused

end GeoLean.TermWireRefusalsFixture
