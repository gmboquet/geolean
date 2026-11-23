import GeoLean.Dynamics.E2ECoupledForwardTerminals

namespace GeoLean.E2ECoupledForwardTerminalFixture

open GeoLean.Wire
open GeoLean.Dynamics.ForcedMultirateHistory GeoLean.Dynamics.ForcedSharedAgeSupport
open GeoLean.Dynamics.FEMForcingTransfer (Registration)
open GeoLean.Dynamics.E2ECoupledForwardTerminals

private def candidate (name slow fast : String) : Value :=
  .object [("history_id", .string name), ("slow_offset", .string slow), ("fast_offset", .string fast),
    ("poisson_rate", .object []), ("registered_before_outcomes", .bool true)]

private def protocol : Value := .object [
  ("candidates", .array [candidate "first" "0/1" "1/1", candidate "second" "1/4" "3/2"])]

private def alignment : Value := .object [
  ("format", .string "scicert-e2e-shared-bp-acquisition-alignment/2"),
  ("candidate_forcing_law", .string "shift-registered-forcing-by-candidate-offset/v1")]

private def model : Model := ⟨⟨0, 1, 0⟩, ⟨0, 0, 1⟩, (⟨0, 0⟩, ⟨2, 2⟩)⟩

private def base : History :=
  ⟨model, 2, 4, 1, 1, ⟨0, ⟨0, 0⟩, 1, 0, 0⟩, false, [], [], (⟨1, 0, 0⟩, ⟨0, 1, 0⟩)⟩

private def registration : Registration := ⟨"affine", [], false, 1, 0, 1, 1⟩

private def second : History :=
  { base with model := { model with slow.offset := 1/4, fast.offset := 3/2 } }

theorem different_coupled_terminals :
    (projectHistory protocol base registration 0 0 1 "first").map ProjectedHistory.bounds =
      some ⟨(1/2, 1/2), (1, 1)⟩ ∧
    (projectHistory protocol base registration 0 0 1 "second").map ProjectedHistory.bounds =
      some ⟨(1, 1), (3/2, 3/2)⟩ := by decide +kernel

theorem check_matches_prospective_law :
    checkCandidateInput protocol alignment "second" base second = some () ∧
    registeredCandidateModel protocol "second" base = some second.model := by decide +kernel

theorem decoupled_substitution_refused :
    checkCandidateInput protocol alignment "second" base { second with model.slow.otherRate := 0 } = none :=
  by decide +kernel

theorem changed_initial_state_refused :
    checkCandidateInput protocol alignment "second" base { second with initial.value.slow := 1/4 } = none :=
  by decide +kernel

theorem unregistered_history_refused :
    (projectHistory protocol base registration 0 0 1 "unknown").isNone = true := by decide +kernel

#print axioms different_coupled_terminals
#print axioms check_matches_prospective_law
#print axioms decoupled_substitution_refused
#print axioms changed_initial_state_refused
#print axioms unregistered_history_refused

end GeoLean.E2ECoupledForwardTerminalFixture
