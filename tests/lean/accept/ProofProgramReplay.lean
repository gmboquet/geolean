import GeoLean.Language.ProofProgram

namespace GeoLean.ProofProgramReplayFixture

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Proof.Program GeoLean.Proof.Replay
open GeoLean.General.LinearSystem GeoLean.Statistics
open GeoLean.Scientific.Shared

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def bytes (text : String) := text.toUTF8.data.toList
private def packet := bytes (include_str "../../fixtures/proof_program_replay/program.json")
private def request := bytes (include_str "../../fixtures/proof_program_replay/request.json")
private def solverPacket := bytes (include_str "../../fixtures/solver_replay/approximate-inverse-packet.json")
private def solverRequest := bytes (include_str "../../fixtures/proof_program_replay/solver-request.json")
private def meanPacket := bytes (include_str "../../fixtures/proof_program_replay/mean-source.json")
private def meanRequest := bytes (include_str "../../fixtures/proof_program_replay/mean-request.json")

private def limits : Limits := {bytes := 16384}
private def solverClaim : Claim :=
  ⟨⟨⟨2, [0, 2, 4], [0, 1, 0, 1], [1, 2, 3, 4]⟩, [1, 1], [0, 0], some ⟨2, [4, -3]⟩⟩, 1⟩
private def solverData : Packet :=
  ⟨solverClaim.approximation,
    .approximate ⟨2, [0, 2, 4], [0, 1, 0, 1], [-9/5, 9/10, 27/20, -9/20]⟩ (1/10), 2⟩
private def solverCertificate : GeoLean.General.SolverSource.OriginalCertificate
    solverPacket solverRequest limits 4096 solverClaim where
  data := solverData
  eta := 9/10
  packet_decoded := by decide +kernel
  request_decoded := by decide +kernel
  exact_problem := rfl
  numeric_valid := by decide +kernel

private def meanParameters : BoundedIID.Parameters := ⟨1000, 0, 1, 1/1000, 1/20, 51/1000, 1/20, 4⟩
private def meanClaim := BoundedIIDSource.claim meanParameters
private def meanCertificate : BoundedIIDSource.OriginalCertificate meanPacket meanRequest limits meanClaim :=
  ⟨meanParameters, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩

private def solverId := "sha256:d1f7847012bbd50da10442cc76f11f2443b6b055a0fcee68a1092caba11ef684"
private def meanId := "sha256:c36f09333bea6f6554d9ff32f11ee876be983f1b59f7b3a88ca1d49e75d9aa61"
private def rootId := "sha256:a3fc70ca6419e322b04306a23960233f69d9b3777b25ca8ce4d0cb600e7f51b1"
private def sourceId := "sha256:334d6f6746b3f3a0dcb244c4c7fa7340b8e1d202ca9bd3d453fa8971fd6c9504"

private def solverRef : BlobRef :=
  ⟨"sha256:e1695427843f3c11d3f130feb3e2e84d0c0d4d98e5ee8d56c692dedfaf43007b", 2147, "application/json"⟩
private def solverRequestRef : BlobRef :=
  ⟨"sha256:8434b8cc0c6acbebfd3180691fd949c8d7af236d119d3e6860df617e664ed898", 268, "application/json"⟩
private def meanRef : BlobRef :=
  ⟨"sha256:f3bfb2263083d0546c1da707259edaf48ef8c1fe70f18203cbc54ba3d857d8d0", 382, "application/json"⟩
private def meanRequestRef : BlobRef :=
  ⟨"sha256:bf6c7ffef6ab0c6f3ed3a3aaba3f8a9196f5d5a8428878f539fde65f5e65dd45", 219, "application/json"⟩
private def inputs : List Blob :=
  [⟨solverRequestRef, solverRequest⟩, ⟨meanRequestRef, meanRequest⟩, ⟨solverRef, solverPacket⟩, ⟨meanRef, meanPacket⟩]
private def leaves : List (Leaf inputs) :=
  [.solver ⟨solverId, solverRef, solverRequestRef, solverPacket, solverRequest, limits, 4096,
    solverClaim, by decide +kernel, by decide +kernel, solverCertificate⟩,
   .mean ⟨meanId, meanRef, meanRequestRef, meanPacket, meanRequest, limits,
    meanClaim, by decide +kernel, by decide +kernel, meanCertificate⟩]

-- Independently computed SHA-256 pairs for the archived bytes. The table is
-- keyed by full preimages so it exercises the replay's preimage construction.
private def preimages : List (List UInt8 × String) :=
  (packet, sourceId) ::
  (Canonical.hashPreimage (bytes (include_str "../../fixtures/proof_program_replay/root-object.json")), rootId) ::
  (Canonical.hashPreimage (bytes (include_str "../../fixtures/proof_program_replay/mean-object.json")), meanId) ::
  (Canonical.hashPreimage (bytes (include_str "../../fixtures/proof_program_replay/solver-object.json")), solverId) ::
  inputs.map (fun input => (input.content, input.reference.digest))

private def fixtureHash (preimage : List UInt8) : String :=
  ((preimages.find? fun entry => entry.1 == preimage).map Prod.snd).getD ""

private def result := replay fixtureHash packet request limits 4096 32 256 inputs leaves

theorem retained_replayed : result.isSome = true := by decide +kernel

attribute [local irreducible] result

private def intended : Request :=
  ⟨sourceId, 0, rootId, .conjunction (.atom (.solver solverClaim)) (.atom (.mean meanClaim)), []⟩
private theorem intended_decoded :
    decodeBytes (GeoLean.Proof.Source.request? 4096 32) request limits = some intended := by decide +kernel

theorem retained_original_root :
    ∃ checked, result = some checked ∧
      checked.view.raw.roots[0]? = some rootId ∧ checked.root.node.reference = rootId ∧
      checked.root.node.assumptions = [] ∧ fixtureHash packet = sourceId ∧
      checked.view.inventory.declarations.length + checked.view.inventory.nodes.length =
        checked.view.raw.entries.length ∧
      solverClaim.denotation ∧ meanClaim.coverage := by
  let checked := result.get retained_replayed
  have accepted : result = some checked := Option.eq_some_of_isSome retained_replayed
  have exactRequest : checked.request = intended :=
    Option.some.inj (checked.request_decoded.symm.trans intended_decoded)
  obtain ⟨_, _, index, _, reference, _, effects, source, _, _, complete, _, denotation⟩ :=
    GeoLean.Language.ProofProgram.closed_solver_mean_root checked
      (solver := solverClaim) (mean := meanClaim)
      (congrArg Request.claim exactRequest) (congrArg Request.assumptions exactRequest)
  refine ⟨checked, accepted, ?_, ?_, effects, ?_, complete, denotation⟩
  · simpa only [exactRequest] using index
  · simpa only [exactRequest] using reference
  · simpa only [exactRequest] using source

theorem retained_composition : solverClaim.denotation ∧ meanClaim.coverage := by
  obtain ⟨_, _, _, _, _, _, _, denotation⟩ := retained_original_root
  exact denotation

theorem changed_packet_bytes_refused :
    (replay fixtureHash (32 :: packet) request limits 4096 32 256 inputs leaves).isNone = true := by decide +kernel

#print axioms retained_replayed
#print axioms retained_original_root
#print axioms retained_composition
#print axioms changed_packet_bytes_refused

end GeoLean.ProofProgramReplayFixture
