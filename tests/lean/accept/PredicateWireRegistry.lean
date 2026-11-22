import GeoLean.Wire.Scientific.Claims.ClaimCompleteness
import GeoLean.Wire.Scientific.Claims.PropositionElaboration

namespace GeoLean.PredicateWireRegistryFixture

open GeoLean.Wire GeoLean.Scientific GeoLean.Scientific.Claims

set_option maxRecDepth 50000
set_option maxHeartbeats 20000000

private def reference (kind : String) : Argument :=
  .object ⟨"sha256:0000000000000000000000000000000000000000000000000000000000000000", kind, "0.2"⟩

private def literal (value : String) (unit : Dimension) : Json :=
  .object [("tag", .string "literal"), ("unit", dimensionValue unit), ("value", .string value)]

private def quantity : Argument := .term (literal "1/1" dimensionless)
private def coordinate : Argument := .term (.object [("tag", .string "nat"), ("value", .integer 0)])
private def observations : Argument := .term (.object [("index", .integer 0), ("tag", .string "var")])

private def predicate (wireName : String) (args : List Argument) : Json :=
  .object [("args", .array (args.map argumentValue)), ("symbol", .string wireName), ("tag", .string "predicate")]

private structure PredicateCase where
  wireName : String
  symbol : Symbol
  arguments : List Argument

private def registry : List PredicateCase := [
  ⟨"matrix_stable/v1", .matrixStable, [reference "matrix", quantity]⟩,
  ⟨"vector_error/v1", .vectorError, [reference "model", reference "vector", reference "vector", quantity]⟩,
  ⟨"qoi_error/v1", .qoiError, [reference "model", reference "vector", reference "vector", coordinate, quantity]⟩,
  ⟨"pointwise_enclosure/v1", .pointwiseEnclosure, [reference "model", reference "vector", quantity]⟩,
  ⟨"exp_lower/v1", .expLower, [quantity, quantity]⟩,
  ⟨"mean_coverage/v1", .meanCoverage, [reference "experiment", reference "procedure"]⟩,
  ⟨"physical_mean_coverage/v1", .physicalMeanCoverage, [reference "procedure", reference "physical-target", quantity]⟩,
  ⟨"mean_discrepancy/v1", .meanDiscrepancy, [reference "model", reference "physical-target", quantity]⟩,
  ⟨"false_acceptance_upper/v1", .falseAcceptance, [reference "certificate", quantity, quantity]⟩,
  ⟨"parameter_class_nonempty/v1", .parameterNonempty, [reference "experiment"]⟩,
  ⟨"parameter_in_class/v1", .parameterInClass, [reference "experiment", quantity]⟩,
  ⟨"coverage_membership/v1", .coverageMembership, [reference "experiment", reference "procedure", quantity, observations]⟩,
  ⟨"event_failure_upper/v1", .eventFailure, [reference "event", quantity]⟩,
  ⟨"joint_event_failure_upper/v1", .jointFailure, [reference "event", reference "event", quantity]⟩,
  ⟨"event_inclusion/v1", .eventInclusion, [reference "event", reference "event"]⟩]

private def decodedExactly (entry : PredicateCase) : Bool :=
  match decodeProposition 1 (predicate entry.wireName entry.arguments) with
  | some (.atom symbol args) => decide (symbol = entry.symbol ∧ args = entry.arguments)
  | _ => false

theorem registered_signatures_round_trip : registry.map PredicateCase.symbol = symbols ∧
    registry.all decodedExactly = true := by decide +kernel

theorem unknown_predicate_refused :
    (decodeProposition 1 (predicate "exp_lower/v2" [quantity, quantity])).isNone = true := by decide +kernel

theorem wrong_reference_kind_refused :
    (decodeProposition 1 (predicate "matrix_stable/v1" [reference "vector", quantity])).isNone = true := by decide +kernel

theorem joint_failure_needs_event_and_risk :
    (decodeProposition 1 (predicate "joint_event_failure_upper/v1" [quantity])).isNone = true := by decide +kernel

private def checkedExp (first : Argument) : Bool :=
  match decodeProposition 1 (predicate "exp_lower/v1" [first, quantity]) with
  | none => false
  | some source => (elaborateProposition 3 [] [] source).isSome

-- The two guarded arguments have the exact dimensionless type required by the rule.
-- The proof of the resulting inequality is a separate method obligation.
theorem guarded_exp_terms_accept : checkedExp quantity = true := by decide +kernel

private def length : Dimension := ⟨[1, 0, 0, 0, 0, 0, 0], by decide⟩
private def divisionByZero : Json := callValue "q.div/v1" [literal "1/1" dimensionless, literal "0/1" dimensionless]

theorem guarded_exp_invalid_terms_refused :
    checkedExp (.term (literal "1/1" length)) = false ∧
      checkedExp (.term divisionByZero) = false := by decide +kernel

#print axioms registered_signatures_round_trip
#print axioms unknown_predicate_refused
#print axioms wrong_reference_kind_refused
#print axioms joint_failure_needs_event_and_risk
#print axioms guarded_exp_terms_accept
#print axioms guarded_exp_invalid_terms_refused

end GeoLean.PredicateWireRegistryFixture
