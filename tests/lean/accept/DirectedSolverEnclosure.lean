import GeoLean.General.SolverReplay
import Mathlib.Tactic.Eval

namespace GeoLean.DirectedSolverEnclosureFixture
open GeoLean.General.LinearSystem GeoLean.General.SolverSource GeoLean.General.SolverReplay
open GeoLean.Wire
open scoped BigOperators

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def packetSource : String := include_str "../../fixtures/solver_replay/dominance-packet.json"
private def requestSource : String := include_str "../../fixtures/solver_replay/dominance-request.json"
private def packet : String := eval% ((packetSource.replace r#""upper":"2/1""# r#""upper":"5/3""#).replace
  r#""outward_rounding":"not-required""#
  r#""outward_rounding":"finite-ieee-enclosure/v1","residual_upper_enclosure":{"format":"binary32","lower":"0x3fd55555","upper":"0x3fd55556"}"#)

private def bytes (source : String) := source.toUTF8.data.toList
private def limits : Limits := {bytes := 8192}
private def run (source : String) := replay (bytes source) (bytes requestSource) limits 4096

private def approximation : Approximation :=
  ⟨⟨2, [0, 2, 4], [0, 1, 0, 1], [4, 1, 1, 3]⟩, [1, 1], [0, 0], some ⟨2, [4, -3]⟩⟩

private def ieee : SourcePacket :=
  ⟨⟨approximation, .dominance 2, 5 / 3⟩, ⟨GeoLean.General.IEEEResidual.binary32, 0x3fd55555, 0x3fd55556⟩⟩

private def expected : Result := ⟨.ieee ieee, ⟨approximation, 1⟩⟩

private theorem packet_loaded :
    Fields.decodeBytes (decodeWitness 4096) (bytes packet) limits = some expected.witness := by
  decide +kernel

private theorem request_loaded :
    Fields.decodeBytes (decodeClaim 4096) (bytes requestSource) limits = some expected.requested := by
  decide +kernel

private theorem arithmetic_checked : expected.witness.arithmetic := by
  change ValidArithmetic ieee
  unfold ValidArithmetic
  decide +kernel

private theorem problem_checked : Valid expected.witness.linear 0 expected.requested.radius := by
  decide +kernel

theorem original_adjacent_enclosure_replayed : run packet = .ok expected :=
  replay_of_valid_witness request_loaded packet_loaded rfl arithmetic_checked problem_checked

theorem exact_adjacent_rationals :
    (IEEE.checkEnclosure ieee.linear.residualUpper ieee.residualEnclosure).map
      (fun checked => (checked.lower.rational, checked.upper.rational)) =
        some ((13981013 / 8388608 : ℚ), (6990507 / 4194304 : ℚ)) := by
  decide +kernel

theorem original_coordinate_radius : expected.radius = (5 / 6 : ℚ) := by
  decide +kernel

theorem original_residual_bounded_by_exact_outward_word :
    (∑ i, residual ieee.linear.approximation i ^ 2) ≤ (6990507 / 4194304 : ℚ) ^ 2 := by
  obtain ⟨upper, decoded, bound⟩ :=
    (replay_sound original_adjacent_enclosure_replayed).ieee_outward_residual_upper (data := ieee) rfl
  have selected : IEEE.decode ieee.residualEnclosure.format ieee.residualEnclosure.upper =
      some ⟨false, 6990507 / 4194304⟩ := by decide +kernel
  have same := Option.some.inj (decoded.symm.trans selected)
  simpa only [same, IEEE.FiniteValue.rational, if_false] using bound

#print axioms original_adjacent_enclosure_replayed
#print axioms exact_adjacent_rationals
#print axioms original_coordinate_radius
#print axioms original_residual_bounded_by_exact_outward_word

end GeoLean.DirectedSolverEnclosureFixture
