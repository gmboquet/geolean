import GeoLean.Proof.Replay

namespace GeoLean.OriginalUnitFEMMeanFixture

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Proof.Program GeoLean.Proof.Replay
open GeoLean.Scientific.Shared GeoLean.Wire.Graph

set_option maxRecDepth 50000
set_option maxHeartbeats 80000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def packet := bytes (include_str "../../fixtures/w48_unit_fem_mean/program.json")
private def request := bytes (include_str "../../fixtures/w48_unit_fem_mean/request.json")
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

private def sourceId := "sha256:78f32c9e2fe86461d771c022bf3cd305be8b3779a8d95db84fa785723554578d"
private def rootId := "sha256:e45b995fb7426222e79ed0c5dd026f39f318519feedff0f96d13810dc782c2ba"
private def baseId := "sha256:5d07ae14f11975ad9288a58b9dc207434d1ec18cf4d5994943bb4d036f1aa277"
private def variationId := "sha256:24c36b9b5e1eb27429813823562f395d8f44bbc17320fede69ecb01ea828c4ab"
private def meanId := "sha256:95feb9e2bd742042003c70bef9182fb058f8661df2342705859223055900275f"

private def nodeDigests : List String := [
  "sha256:24c36b9b5e1eb27429813823562f395d8f44bbc17320fede69ecb01ea828c4ab",
  "sha256:2d36b19f1a79d29eee3ee08bc91542d86bd24f46cd82c3a6d25ce224f8f15f9f",
  "sha256:422aaf1d7fd8ac43fc2d3d6f6d682df9a7f20b9894cef260d27ffc36c7c53a92",
  "sha256:43c040e2df5d205f8b1298e00e3fdc007da004a00358743b9d280586b671c201",
  "sha256:5d07ae14f11975ad9288a58b9dc207434d1ec18cf4d5994943bb4d036f1aa277",
  "sha256:8fc5bed20d079eedcb9bfb7261dbb225d881c1b8f00fa7b45835549ccbab2d85",
  "sha256:95feb9e2bd742042003c70bef9182fb058f8661df2342705859223055900275f",
  "sha256:acdf0b720c9ba605174c063c0403daadf627ca73988d77fca8c09b7b4dda3c55",
  "sha256:e45b995fb7426222e79ed0c5dd026f39f318519feedff0f96d13810dc782c2ba"
]

private def energyLeaf (reference : String) (source request : Blob)
    (sourceExact : blob inputs source.reference = some source.content)
    (requestExact : blob inputs request.reference = some request.content) :
    Option (Leaf inputs) := do
  let proof ← (GeoLean.FEM.Source.Wire.replay source.content request.content limits 4096 1).toOption
  some (.femEnergy ⟨reference, source.reference, request.reference, source.content, request.content,
    limits, 4096, 1, proof.1, sourceExact, requestExact, proof.2⟩)

private def leaves : Option (List (Leaf inputs)) := do
  let base ← energyLeaf baseId basePacket baseRequest (by decide +kernel) (by decide +kernel)
  let variation ← energyLeaf variationId variationPacket variationRequest (by decide +kernel) (by decide +kernel)
  let bounded ← (GeoLean.Statistics.BoundedIIDSource.replay meanPacket.content meanRequest.content limits).toOption
  let mean : Leaf inputs := .mean ⟨meanId, meanPacket.reference, meanRequest.reference,
    meanPacket.content, meanRequest.content, limits, bounded.1, by decide +kernel, by decide +kernel, bounded.2⟩
  some [base, variation, mean]

private def objectOriginals :=
  (include_str "../../fixtures/w48_unit_fem_mean/original-objects.jsonl").splitOn "\n"

private def preimages : List (List UInt8 × String) :=
  (packet, sourceId) ::
  (objectOriginals.zip nodeDigests).map (fun entry => (Canonical.hashPreimage (bytes entry.1), entry.2)) ++
  inputs.map (fun input => (input.content, input.reference.digest))

private def measuredHash (known : List (List UInt8 × String)) (input : List UInt8) : String :=
  ((known.find? fun entry => entry.1 == input).map Prod.snd).getD ""

private def fixtureHash := measuredHash preimages

def acceptsProgram (programBytes requestBytes : List UInt8)
    (additionalPreimages : List (List UInt8 × String) := []) : Bool :=
  let hash := measuredHash (additionalPreimages ++ preimages)
  (leaves.bind (replay hash programBytes requestBytes limits 4096 32 256 inputs)).isSome

def acceptsRequest (requestBytes : List UInt8) : Bool :=
  acceptsProgram packet requestBytes

/-- Inspect the exact claim and effect comparisons of the selected original root. -/
def requestAgreement (requestBytes : List UInt8) : Option (Bool × Bool) := do
  let request ← decodeBytes (GeoLean.Proof.Source.request? 4096 32) requestBytes limits
  let view ← decodeBytes (view? 4096 32 256 request) packet limits
  let sourceLeaves ← leaves
  let nodes ← buildNodes view.selected.declarations inputs sourceLeaves view.selected.nodes []
  let root ← findNode nodes view.selected.root
  some (decide (root.claim = request.claim), decide (root.assumptions.Perm request.assumptions))

-- Run the original-byte checker at the executable boundary. The named
-- theorem below proves the exact guarantees of any certificate it returns.
#guard acceptsRequest request
#eval acceptsRequest request

private def decodedRequest := decodeBytes (GeoLean.Proof.Source.request? 4096 32) request limits

private theorem request_admitted : decodedRequest.isSome = true := by decide +kernel

private def requested := decodedRequest.get request_admitted

private def unitClaim? := match requested.claim with
  | .atom (.unitFEMMean 1 claim) => some claim
  | _ => none

private theorem unit_claim_present : unitClaim?.isSome = true := by decide +kernel

private def unitClaim := unitClaim?.get unit_claim_present

theorem original_request_root_is_exact :
    requested.claim = .atom (.unitFEMMean 1 unitClaim) ∧ requested.index = 0 ∧
      requested.source = sourceId ∧ requested.reference = rootId ∧ requested.assumptions = [] := by
  decide +kernel

theorem original_units_and_radii :
    unitClaim.units ⟨0, by decide⟩ = 3 ∧ unitClaim.units ⟨1, by decide⟩ = 2 ∧
      unitClaim.energyRadius = 7/2 ∧ unitClaim.outputRadius = 161/2 ∧ unitClaim.totalRadius = 2263/20 ∧
      unitClaim.base.procedure.base.statistics.risk = 1/20 := by
  decide +kernel

theorem original_context_and_mean_denotation
    (checked : Checked fixtureHash packet request limits 4096 32 256 inputs) :
      checked.view.raw.roots[0]? = some rootId ∧
      checked.root.node.reference = rootId ∧
      checked.root.node.assumptions = [] ∧
      HashesConfirmed fixtureHash checked.requests ∧
      checked.view.inventory.declarations.length + checked.view.inventory.nodes.length =
        checked.view.raw.entries.length ∧ unitClaim.denotation 1 := by
  have exactRequest : checked.request = requested :=
    Option.some.inj (checked.request_decoded.symm.trans (Option.eq_some_of_isSome request_admitted))
  obtain ⟨exactClaim, exactIndex, _, exactReference, noAssumptions⟩ := original_request_root_is_exact
  have checkedClaim : checked.request.claim = .atom (.unitFEMMean 1 unitClaim) :=
    (congrArg Request.claim exactRequest).trans exactClaim
  obtain ⟨_, _, index, reference, _, assumptions, _, _, _, hashes, inventory, _, denotation⟩ :=
    checked.unitFEMMean_root_sound checkedClaim
  have noEffects : checked.root.node.assumptions = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro id member
    have active := (assumptions id).mp member
    simp [exactRequest, noAssumptions] at active
  have holds : Logic.holds atomMeaning (assumption checked.view.selected.declarations)
      checked.request.assumptions () := by simp [Logic.holds, exactRequest, noAssumptions]
  refine ⟨?_, ?_, noEffects, hashes, inventory, denotation holds⟩
  · simpa only [exactRequest, exactIndex, exactReference] using index
  · simpa only [exactRequest, exactReference] using reference

#print axioms original_request_root_is_exact
#print axioms original_units_and_radii
#print axioms original_context_and_mean_denotation

end GeoLean.OriginalUnitFEMMeanFixture
