import GeoLean.General.SolverSource
import GeoLean.Wire.IEEE

namespace GeoLean.ExactArraysOriginalPositiveFixture

open GeoLean.General.IEEEResidual GeoLean.Wire.IEEE
open GeoLean.General.LinearSystem GeoLean.General.SolverSource
open GeoLean.Wire GeoLean.Wire.Fields

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

private def limits : Limits := {bytes := 8192}
private def packet : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-packet.json").toUTF8.data.toList
private def request : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-request.json").toUTF8.data.toList

private def selected : CSR := ⟨2, [0, 2, 4], [0, 1, 0, 1], [4, 1, 1, 3]⟩
private def approximation : Approximation := ⟨selected, [1, 1], [0, 0], some ⟨2, [4, -3]⟩⟩
private def claim : Claim := ⟨approximation, 1⟩

private def certificate : OriginalCertificate packet request limits 32 claim where
  data := ⟨approximation, .dominance 2, 2⟩
  eta := 0
  packet_decoded := by decide +kernel
  request_decoded := by decide +kernel
  exact_problem := rfl
  numeric_valid := by decide +kernel

private def decodeWords (format : Format) (words : List Nat) : Option (List ℚ) :=
  words.mapM fun word => (decode format word).map FiniteValue.rational

theorem supported_word_widths_match_original_entries :
    decodeWords binary32 [0x40800000, 0x3f800000, 0x3f800000, 0x40400000] = some selected.values ∧
    decodeWords binary64 [0x4010000000000000, 0x3ff0000000000000, 0x3ff0000000000000,
      0x4008000000000000] = some selected.values := by
  decide +kernel

theorem exact_csr_from_request :
    (decodeBytes (decodeClaim 32) request limits).map (fun item => item.approximation.operator) = some selected :=
  congrArg (Option.map (fun item : Claim => item.approximation.operator)) certificate.request_decoded

theorem original_solve_has_claim_denotation : claim.denotation := certificate.sound.2

#print axioms supported_word_widths_match_original_entries
#print axioms exact_csr_from_request
#print axioms original_solve_has_claim_denotation

end GeoLean.ExactArraysOriginalPositiveFixture
