import GeoLean.General.AuthorityEffects

namespace GeoLean.TargetMembershipTransportFixture

open GeoLean.General

private def even (state : Nat) : Bool := state % 2 == 0

private def sourceTarget : FiniteTarget Nat Nat where
  source := ⟨"sha256:48036114dd6fed231a912217a7cc617f464a05af9610f134fbe524411b7cf1fc", 40⟩
  states := [1, 2, 3, 4]
  assumptions := [even]
  output := fun state => state + 10

private def destinationTarget : FiniteTarget Nat Nat where
  source := ⟨"sha256:03dd3a378cdd494a242fe8229430a3fec42743a9e80333bfdb8297e1e87738ca", 45⟩
  states := [6, 12, 15]
  assumptions := [even]
  output := fun state => state + 20

private def approvedMap : FiniteTargetMap Nat Nat Nat where
  source := sourceTarget.source
  destination := destinationTarget.source
  stateMap := fun state => 3 * state
  outputMap := fun value => 3 * (value - 10) + 20
  claim := .modelConditional

private def invariantMap : FiniteTargetMap Nat Nat Nat :=
  ⟨sourceTarget.source, sourceTarget.source, id, id, .invariant⟩

theorem selected_assumptions_determine_actual_outputs :
    sourceTarget.admittedStates = [2, 4] ∧ sourceTarget.values = [12, 14] ∧
      destinationTarget.admittedStates = [6, 12] ∧ destinationTarget.values = [26, 32] := by
  decide +kernel

theorem approved_map_accepts_actual_source_value :
    approvedMap.check sourceTarget destinationTarget 14 = true := by decide +kernel

theorem checked_target_membership_and_complete_image :
    (∃ state ∈ sourceTarget.admittedStates, sourceTarget.output state = 14 ∧
      approvedMap.stateMap state ∈ destinationTarget.admittedStates ∧
      destinationTarget.output (approvedMap.stateMap state) = 32) ∧
    ∀ value, value ∈ destinationTarget.values ↔
      ∃ original ∈ sourceTarget.values, approvedMap.outputMap original = value :=
  FiniteTargetMap.check_member_and_image approved_map_accepts_actual_source_value

theorem actual_invariance_is_admitted :
    invariantMap.check sourceTarget sourceTarget 14 = true ∧
      ∀ value ∈ sourceTarget.values, invariantMap.outputMap value = value := by
  have accepted : invariantMap.check sourceTarget sourceTarget 14 = true := by decide +kernel
  exact ⟨accepted, FiniteTargetMap.check_invariant accepted rfl⟩

theorem unrealized_source_value_refused :
    approvedMap.check sourceTarget destinationTarget 13 = false := by decide +kernel

theorem contradictory_assumptions_refused :
    approvedMap.check {sourceTarget with assumptions := [fun state => state == 2, fun state => state == 4]}
      destinationTarget 14 = false ∧
    approvedMap.check sourceTarget
      {destinationTarget with assumptions := [fun state => state == 6, fun state => state == 12]}
      14 = false := by decide +kernel

theorem inaccurate_state_or_output_map_refused :
    FiniteTargetMap.check {approvedMap with stateMap := fun _ => 6} sourceTarget destinationTarget 14 = false ∧
    FiniteTargetMap.check {approvedMap with outputMap := fun _ => 26} sourceTarget destinationTarget 14 = false := by
  decide +kernel

theorem unmapped_destination_output_refused :
    approvedMap.check sourceTarget {destinationTarget with states := destinationTarget.states ++ [18]}
      14 = false := by decide +kernel

private def permutedMap : FiniteTargetMap Nat Nat Nat :=
  {invariantMap with
    stateMap := fun state => if state = 2 then 4 else 2
    outputMap := fun value => if value = 12 then 14 else 12
    claim := .modelConditional}

theorem forged_invariance_on_permutation_refused :
    permutedMap.check sourceTarget sourceTarget 14 = true ∧
    FiniteTargetMap.check {permutedMap with claim := .invariant} sourceTarget sourceTarget 14 = false := by
  decide +kernel

theorem unsupported_causal_and_physical_claims_refused :
    FiniteTargetMap.check {approvedMap with claim := .causal} sourceTarget destinationTarget 14 = false ∧
    FiniteTargetMap.check {approvedMap with claim := .physical} sourceTarget destinationTarget 14 = false := by
  decide +kernel

theorem foreign_selector_pins_refused :
    FiniteTargetMap.check {approvedMap with source := destinationTarget.source} sourceTarget destinationTarget 14 = false ∧
    FiniteTargetMap.check {approvedMap with destination := sourceTarget.source} sourceTarget destinationTarget 14 = false := by
  decide +kernel

#print axioms selected_assumptions_determine_actual_outputs
#print axioms approved_map_accepts_actual_source_value
#print axioms checked_target_membership_and_complete_image
#print axioms actual_invariance_is_admitted
#print axioms unrealized_source_value_refused
#print axioms contradictory_assumptions_refused
#print axioms inaccurate_state_or_output_map_refused
#print axioms unmapped_destination_output_refused
#print axioms forged_invariance_on_permutation_refused
#print axioms unsupported_causal_and_physical_claims_refused
#print axioms foreign_selector_pins_refused

end GeoLean.TargetMembershipTransportFixture
