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

#print axioms selected_assumptions_determine_actual_outputs
#print axioms approved_map_accepts_actual_source_value
#print axioms checked_target_membership_and_complete_image
#print axioms actual_invariance_is_admitted

end GeoLean.TargetMembershipTransportFixture
