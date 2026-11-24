import GeoLean.Proof.Source

namespace GeoLean.OriginalFEMBoxMeanFixture

open GeoLean.Proof.Program GeoLean.Proof.Source GeoLean.Scientific.Shared
open GeoLean.Wire GeoLean.Wire.Fields

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList

private def packet := bytes (include_str "../../fixtures/w48_fem_box_mean/program.json")
private def request := bytes (include_str "../../fixtures/w48_fem_box_mean/request.json")
private def limits : Limits := ⟨16384, 128, 2000000, 8192⟩

private def basePacket : Blob :=
  ⟨⟨"sha256:3c93cfa9bff74669b57dcc55a2b9306c4e78b00e4e03ed561a90e537d642db74", 2307, "application/json"⟩,
    bytes (include_str "../../fixtures/w48_fem_box_mean/base-load-packet.json")⟩
private def baseRequest : Blob :=
  ⟨⟨"sha256:8c6545cb9d7f8dcc4deb9af2a9ad4b9c7563bf94985b9035057276bb308fd5e5", 335, "application/json"⟩,
    bytes (include_str "../../fixtures/w48_fem_box_mean/base-load-request.json")⟩
private def variationPacket : Blob :=
  ⟨⟨"sha256:d8134c07d6450623a815667cffe478b92bfeeecd10407aa9fee157a6c33e74b7", 2307, "application/json"⟩,
    bytes (include_str "../../fixtures/w48_fem_box_mean/parameter-load-packet.json")⟩
private def variationRequest : Blob :=
  ⟨⟨"sha256:f2a87841d44d2970af08b7534083281be19063c9387718ee74616bca4abf132c", 335, "application/json"⟩,
    bytes (include_str "../../fixtures/w48_fem_box_mean/parameter-load-request.json")⟩
private def meanPacket : Blob :=
  ⟨⟨"sha256:34a0dd2c2c0fc79e2aa520353bec4e16090974760170c8ce47be1b620b87dcc1", 292, "application/json"⟩,
    bytes (include_str "../../fixtures/w48_fem_box_mean/bounded-iid-packet.json")⟩
private def meanRequest : Blob :=
  ⟨⟨"sha256:7573be92e5fe109c20ab89965d27f9d3e3400cd3f59eef55bb6468863653b432", 224, "application/json"⟩,
    bytes (include_str "../../fixtures/w48_fem_box_mean/bounded-iid-request.json")⟩
private def inputs : List Blob :=
  [basePacket, baseRequest, variationPacket, variationRequest, meanPacket, meanRequest]

-- Explicit typed projections keep the finite witness checks independent of
-- repeated reduction of the original-byte decoders.
open GeoLean.FEM.Source
open GeoLean.Statistics

private def points : List (List ℚ) := [[1, 1], [0, 0], [3, 0], [0, 3]]
private def cells : List (List Nat) := [[0, 2, 3], [0, 1, 3], [0, 1, 2]]
private def firstPlanes : List Plane := [⟨[0, 0], 0⟩, ⟨[-2, -1], -3⟩, ⟨[-1, -2], -3⟩]
private def secondPlanes : List Plane := [⟨[2, 1], 3⟩, ⟨[0, 0], 0⟩, ⟨[1, -1], 0⟩]
private def thirdPlanes : List Plane := [⟨[1, 2], 3⟩, ⟨[-1, 1], 0⟩, ⟨[0, 0], 0⟩]

private def geometry : Geometry :=
  ⟨[firstPlanes, secondPlanes, thirdPlanes], [0, 4, 7, 3, 1, 8, 6, 2, 5],
    List.replicate 9 [0, 1],
    List.replicate 3 firstPlanes ++ List.replicate 3 secondPlanes ++ List.replicate 3 thirdPlanes,
    0, 3⟩

private def baseData : GeoLean.FEM.Source.Wire.Packet := {
  model := ⟨points, cells, [1, 1, 1], 1⟩
  candidate := ⟨[1, 0, 0, 0]⟩
  witness := {
    geometry := geometry
    gradients := [[-1, -1], [1, 0], [0, 1]]
    conormals := [[3, 3], [-2, -1], [-1, -2], [-3, 0], [2, 1], [1, -1], [0, -3], [1, 2], [-1, 1]]
    fluxConstants := List.replicate 3 [0, 0]
    fluxDrifts := [-3 / 2, -3 / 2, -3 / 2]
    radius := 3
  }
}

private def variationData : GeoLean.FEM.Source.Wire.Packet := {
  model := { baseData.model with loads := [1, 2, 3] }
  candidate := ⟨[1 / 2, 0, 0, 0]⟩
  witness := { baseData.witness with
    gradients := [[-1 / 2, -1 / 2], [1 / 2, 0], [0, 1 / 2]]
    fluxDrifts := [-3 / 2, -3, -9 / 2]
    radius := 2
  }
}

private def energyClaim (data : GeoLean.FEM.Source.Wire.Packet) : Claim :=
  ⟨data.model, data.candidate, data.witness.radius⟩

private def energyLeaf (reference : String) (packet request : Blob) (data : GeoLean.FEM.Source.Wire.Packet)
    (packetOriginal : blob inputs packet.reference = some packet.content)
    (requestOriginal : blob inputs request.reference = some request.content)
    (packetRead : decodeBytes (GeoLean.FEM.Source.Wire.decodePacket 4096 1) packet.content limits = some data)
    (requestRead : decodeBytes (GeoLean.FEM.Source.Wire.decodeClaim 4096 1) request.content limits =
      some (energyClaim data))
    (valid : data.witness.Valid data.model data.candidate 1) : Leaf inputs :=
  .femEnergy ⟨reference, packet.reference, request.reference, packet.content, request.content, limits,
    4096, 1, energyClaim data, packetOriginal, requestOriginal,
    ⟨data, packetRead, requestRead, rfl, rfl, valid, le_rfl⟩⟩

private def meanParameters : BoundedIID.Parameters := ⟨100, -319 / 2, 167, 161, 653 / 10, 2263 / 10, 1 / 20, 8⟩
private def statistics := BoundedIIDSource.claim meanParameters

private def baseDigest := "sha256:5d07ae14f11975ad9288a58b9dc207434d1ec18cf4d5994943bb4d036f1aa277"
private def variationDigest := "sha256:24c36b9b5e1eb27429813823562f395d8f44bbc17320fede69ecb01ea828c4ab"
private def statsDigest := "sha256:95feb9e2bd742042003c70bef9182fb058f8661df2342705859223055900275f"
private def familyDigest := "sha256:8fc5bed20d079eedcb9bfb7261dbb225d881c1b8f00fa7b45835549ccbab2d85"
private def integralDigest := "sha256:acdf0b720c9ba605174c063c0403daadf627ca73988d77fca8c09b7b4dda3c55"
private def conditionalDigest := "sha256:2d36b19f1a79d29eee3ee08bc91542d86bd24f46cd82c3a6d25ce224f8f15f9f"
private def graphDigest := "sha256:7412fe127b4d1834ce7b946903f5cb96d35fff182227aa1ab22266a4363ca617"
private def rootDigest := "sha256:422aaf1d7fd8ac43fc2d3d6f6d682df9a7f20b9894cef260d27ffc36c7c53a92"

private def leaves : List (Leaf inputs) :=
  [energyLeaf baseDigest basePacket baseRequest baseData
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   energyLeaf variationDigest variationPacket variationRequest variationData
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
   .mean ⟨statsDigest, meanPacket.reference, meanRequest.reference, meanPacket.content,
     meanRequest.content, limits, statistics, by decide +kernel, by decide +kernel,
     ⟨meanParameters, by decide +kernel, by decide +kernel, rfl, by decide +kernel⟩⟩]

private def family : Family.Claim :=
  ⟨⟨points, cells, 1, 1, [[1, 1, 1], [1, 2, 3]], [⟨-1, 2⟩]⟩,
    ⟨[[1, 0, 0, 0], [1 / 2, 0, 0, 0]]⟩, 7⟩
private def integral : Integral.Claim := ⟨family, [1, 2, 3], 161⟩
private def mean : FEMMean.BoxClaim := ⟨⟨integral, statistics⟩⟩

private def requested : Request := ⟨graphDigest, 0, rootDigest, .atom (.femBoxMean 1 mean), []⟩
private def selected : Selected := ⟨[], [
  ⟨baseDigest, .atom (.femEnergy 1 (energyClaim baseData)), .femEnergy basePacket.reference baseRequest.reference⟩,
  ⟨variationDigest, .atom (.femEnergy 1 (energyClaim variationData)),
    .femEnergy variationPacket.reference variationRequest.reference⟩,
  ⟨familyDigest, .atom (.femFamily 1 family), .femFamily [baseDigest, variationDigest]⟩,
  ⟨integralDigest, .atom (.femIntegral 1 integral), .femIntegral familyDigest ⟨0, 3, 23⟩⟩,
  ⟨statsDigest, .atom (.mean statistics), .mean meanPacket.reference meanRequest.reference⟩,
  ⟨conditionalDigest, .atom (.femMean 1 mean.base), .femMean integralDigest statsDigest⟩,
  ⟨rootDigest, .atom (.femBoxMean 1 mean), .femBoxMean conditionalDigest⟩
], rootDigest⟩

theorem original_request_decodes : decodeBytes (request? 4096 32) request limits = some requested := by
  decide +kernel

theorem original_program_decodes :
    decodeBytes (project 4096 32 256 requested) packet limits = some selected := by
  decide +kernel

theorem original_root_replayed : (certify selected requested inputs leaves).isSome = true := by
  decide +kernel

private def certificate : OriginalCertificate packet request limits 4096 32 256 graphDigest inputs :=
  ⟨requested, selected, original_request_decodes, rfl, original_program_decodes, leaves,
    original_root_replayed⟩

theorem original_box_and_statistics :
    mean.base.output.family.model.parameterCount = 1 ∧
      mean.base.output.family.model.box = [⟨-1, 2⟩] ∧
      mean.base.statistics.count = 100 ∧ mean.base.statistics.risk = 1 / 20 ∧
      mean.base.statistics.lower = -319 / 2 ∧ mean.base.statistics.upper = 167 ∧
      mean.base.statistics.numericalError = 161 ∧ mean.base.statistics.samplingRadius = 653 / 10 ∧
      mean.base.statistics.totalRadius = 2263 / 10 := by
  decide +kernel

theorem original_box_mean_denotation :
    certificate.checked.node.reference = rootDigest ∧ certificate.checked.node.assumptions = [] ∧
      mean.base.Conditional 1 ∧ mean.base.Canonical 1 := by
  have originalProof := certificate.femBoxMean_denotation (d := 1) (claim := mean) rfl
  obtain ⟨_, checkedReference, _, effects, _, _, checkedMean⟩ := originalProof
  have closed : certificate.checked.node.assumptions = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro id member
    have requestedMember := (effects id).mp member
    change id ∈ requested.assumptions at requestedMember
    simp [requested] at requestedMember
  have assumptions : Logic.holds atomMeaning (assumption certificate.selected.declarations)
      certificate.request.assumptions () := by
    change Logic.holds atomMeaning (assumption selected.declarations) requested.assumptions ()
    simp [Logic.holds, requested]
  exact ⟨checkedReference, closed, checkedMean assumptions⟩

private def changedRequest := bytes (include_str "../../fixtures/w48_fem_box_mean/changed-risk-request.json")

private def changedMean : FEMMean.BoxClaim :=
  ⟨{ mean.base with statistics := { mean.base.statistics with risk := 1 / 10 } }⟩

private def changedRequested : Request :=
  { requested with claim := .atom (.femBoxMean 1 changedMean) }

theorem changed_risk_request_decodes :
    decodeBytes (request? 4096 32) changedRequest limits = some changedRequested := by
  decide +kernel

theorem changed_risk_selects_same_root :
    decodeBytes (project 4096 32 256 changedRequested) packet limits = some selected := by
  decide +kernel

theorem changed_claim_refused : (certify selected changedRequested inputs leaves).isNone = true := by
  decide +kernel

#print axioms original_request_decodes
#print axioms original_program_decodes
#print axioms original_root_replayed
#print axioms original_box_and_statistics
#print axioms original_box_mean_denotation
#print axioms changed_risk_request_decodes
#print axioms changed_risk_selects_same_root
#print axioms changed_claim_refused

end GeoLean.OriginalFEMBoxMeanFixture
