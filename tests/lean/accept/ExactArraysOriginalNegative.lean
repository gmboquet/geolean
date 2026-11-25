import GeoLean.General.SolverReplay

namespace GeoLean.ExactArraysOriginalNegativeFixture

open GeoLean.General.LinearSystem GeoLean.General.SolverReplay
open GeoLean.General.SolverSource (decodePacket)
open GeoLean.Wire GeoLean.Wire.Fields

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def limits : Limits := {bytes := 8192}
private def request : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-request.json").toUTF8.data.toList
private def original : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-packet.json").toUTF8.data.toList
private def changed : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-replaced-first-entry-packet.json").toUTF8.data.toList

private def alteredOperator : CSR := ⟨2, [0, 2, 4], [0, 1, 0, 1], [5, 1, 1, 3]⟩
private def alteredPacket : Packet := ⟨⟨alteredOperator, [1, 1], [0, 0], some ⟨2, [4, -3]⟩⟩, .dominance 2, 2⟩

private def refusal (packet : List UInt8) : Option Refusal :=
  match replay packet request limits 32 with
  | .ok _ => none
  | .error reason => some reason

theorem changed_original_is_a_valid_numeric_packet :
    decodeBytes (decodePacket 32) changed limits = some alteredPacket ∧ Valid alteredPacket 0 1 := by
  decide +kernel

theorem selected_request_refuses_changed_operator :
    refusal original = none ∧ refusal changed = some .differentProblem := by
  decide +kernel

#print axioms changed_original_is_a_valid_numeric_packet
#print axioms selected_request_refuses_changed_operator

end GeoLean.ExactArraysOriginalNegativeFixture
