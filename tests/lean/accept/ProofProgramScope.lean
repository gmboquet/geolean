import GeoLean.Language.ProofProgram

namespace GeoLean.ProofProgramScopeFixture

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Proof.Replay GeoLean.Proof.Source
open GeoLean.Scientific.Shared

set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

private def truth : Value := .object [("tag", .string "true")]
private def falsity : Value := .object [("tag", .string "false")]
private def reference (kind digest : String) : Value :=
  .object [("kind", .string kind), ("digest", .string digest), ("schema_version", .string "0.5")]
private def envelope (kind : String) (payload : Value) : Value :=
  .object [("kind", .string kind), ("payload", payload), ("schema_version", .string "0.5")]
private def declaration (claim : Value) : Value :=
  envelope "assumption" (.object [("category", .string "mathematical"), ("claim", claim)])
private def node (claim : Value) (rule : List (String × Value)) : Value :=
  envelope "certificate" (.object [("conclusion", claim), ("premises", .array []), ("rule", .object rule)])
private def assumed (claim : Value) (id : String) : Value :=
  node claim [("method", .string "assume/v1"), ("assumption", reference "assumption" id)]

private def closedId := "sha256:7fc4012a3ce5bda3d1dce865bff4ae04185f86c7b430a282e247e8b111010642"
private def contextId := "sha256:9eac4cf8490ca7ce0c93ff678cb303c40b07f54c9861e2da2917036a23223de4"
private def changedContextId := "sha256:f756d0629924c9a42acba80dbbda4d04879e79c4b099939384061b4b20cd8351"
private def openId := "sha256:725eecf3b0026bd3ef1543624ec06e453e535e1a8878259a458e4f402ec02f98"
private def incompatibleId := "sha256:365b36efc4c8d0c30fb6612f17c32ec2440f076fd02f6973a950893d707414c0"
private def staleLinkId := "sha256:e201a78527a61066f054da8dc47ee139d4cfe539a6816ed5bcecbd8d509e364d"

private def closed := node truth [("method", .string "truth/v1")]
private def entry (digest : String) (object : Value) : Value :=
  .object [("digest", .string digest), ("object", object)]
private def packetValue (context : Value) (secondId : String) (second : Value) : Value :=
  .object [("format", .string "scicert-proof-program/0.5"), ("attachments", .array []),
    ("objects", .array [entry closedId closed, context, entry secondId second]),
    ("roots", .array [reference "certificate" closedId, reference "certificate" secondId])]

private def valid :=
  packetValue (entry contextId (declaration falsity)) openId (assumed falsity contextId)
private def incompatible :=
  packetValue (entry changedContextId (declaration truth)) incompatibleId (assumed falsity changedContextId)
private def stalePreimage :=
  packetValue (entry contextId (declaration truth)) staleLinkId (assumed truth contextId)
private def validPin := "sha256:85731e2727a7a11b3d46a8fcb4c3bed7348153a5f9c77b6d617889700f16bc6b"
private def incompatiblePin := "sha256:93d55fbfa95e25250ebc83b8ef6719e561e7e4dccd73f160e6357a0a480a5308"
private def stalePin := "sha256:71c8a60f3905fdb1a8a4181504cdc77c598a0eda00333db8c852312b2432bb33"

-- Exact SHA-256 pairs measured independently with compact sorted-key JSON.
-- The stale case pins the edited packet and node correctly but keeps the old
-- declaration digest even though its envelope now makes a different claim.
private def objectHashes : List (Value × String) :=
  [(closed, closedId), (declaration falsity, contextId), (declaration truth, changedContextId),
    (assumed falsity contextId, openId), (assumed falsity changedContextId, incompatibleId),
    (assumed truth contextId, staleLinkId)]
private def pairs : List (List UInt8 × String) :=
  (Canonical.candidate valid, validPin) :: (Canonical.candidate incompatible, incompatiblePin) ::
  (Canonical.candidate stalePreimage, stalePin) ::
  objectHashes.map (fun (object, digest) => (Canonical.hashPreimage (Canonical.candidate object), digest))
private def hash (preimage : List UInt8) : String :=
  ((pairs.find? fun entry => entry.1 == preimage).map Prod.snd).getD ""

private def requestValue (pin : String) (index : Nat) (id : String) (claim : Value)
    (assumptions : List String) : Value :=
  .object [("format", .string "scicert-proof-request/0.5"), ("source", .string pin),
    ("index", .integer index), ("expected", reference "certificate" id), ("claim", claim),
    ("assumptions", .array (assumptions.map (reference "assumption")))]
private def run (packet request : Value) :=
  replay hash (Canonical.candidate packet) (Canonical.candidate request) {} 4096 32 256 [] []
private def closedRequest (pin : String) := requestValue pin 0 closedId truth []

theorem separate_root_preserves_closed_effect : (run valid (closedRequest validPin)).isSome = true := by decide +kernel
theorem selected_context_is_required :
    (run valid (requestValue validPin 1 openId falsity [contextId])).isSome = true := by decide +kernel
theorem dropped_assumption_refused :
    (run valid (requestValue validPin 1 openId falsity [])).isNone = true := by decide +kernel
theorem changed_selector_refused :
    (run valid (requestValue validPin 1 closedId truth [])).isNone = true := by decide +kernel

private def interpretsSelected (packet request : Value) : Option Bool := do
  let req ← request? 4096 32 request
  let selected ← project 4096 32 256 req packet
  some (GeoLean.Proof.Program.certify selected req [] []).isSome

private def interpretsInventory (packet request : Value) : Option Bool := do
  let req ← request? 4096 32 request
  let view ← view? 4096 32 256 req packet
  let result := GeoLean.Proof.Program.buildNodes view.inventory.declarations [] [] view.inventory.nodes []
  some result.isSome

private def confirmsInventoryHashes (packet request : Value) : Option Bool := do
  let req ← request? 4096 32 request
  let view ← view? 4096 32 256 req packet
  let checks ← hashRequests (Canonical.candidate packet) req view.raw []
  some (checks.all fun check => hash check.preimage == check.declaredDigest)

theorem unused_wrong_context_refused :
    interpretsSelected incompatible (closedRequest incompatiblePin) = some true ∧
      confirmsInventoryHashes incompatible (closedRequest incompatiblePin) = some true ∧
      (run incompatible (closedRequest incompatiblePin)).isNone = true := by decide +kernel
theorem stale_digest_preimage_refused :
    interpretsInventory stalePreimage (closedRequest stalePin) = some true ∧
      (run stalePreimage (closedRequest stalePin)).isNone = true := by decide +kernel

private def retainedDigestProvider (requests : List GeoLean.Wire.Graph.HashRequest)
    (preimage : List UInt8) : String :=
  if preimage ∈ requests.map GeoLean.Wire.Graph.HashRequest.preimage then hash preimage else "outside-scope"

private theorem retainedDigestProvider_agrees (requests : List GeoLean.Wire.Graph.HashRequest) :
    ∀ request ∈ requests, retainedDigestProvider requests request.preimage = hash request.preimage := by
  intro request member
  have retained : request.preimage ∈ requests.map GeoLean.Wire.Graph.HashRequest.preimage :=
    List.mem_map.mpr ⟨request, member, rfl⟩
  simp [retainedDigestProvider, retained]

theorem rebind_preserves_original_graph_request_and_proof :
    ∃ checked, run valid (closedRequest validPin) = some checked ∧
      let rebound := checked.rebindHash (retainedDigestProvider_agrees checked.requests)
      rebound.request = checked.request ∧ rebound.view.selected = checked.view.selected ∧
        rebound.requests = checked.requests ∧ rebound.root = checked.root := by
  have present := separate_root_preserves_closed_effect
  cases accepted : run valid (closedRequest validPin) with
  | none => simp [accepted] at present
  | some checked => exact ⟨checked, rfl, rfl, rfl, rfl, rfl⟩

theorem rebound_confirms_original_identities_and_denotation :
    ∃ checked, run valid (closedRequest validPin) = some checked ∧
      let replacement := retainedDigestProvider checked.requests
      replacement (Canonical.candidate valid) = checked.request.source ∧
      (∀ entry ∈ checked.view.raw.entries,
        replacement (Canonical.hashPreimage (Canonical.candidate entry.envelope)) = entry.reference) ∧
      (Logic.holds GeoLean.Proof.Program.atomMeaning
        (GeoLean.Proof.Program.assumption checked.view.selected.declarations)
        checked.request.assumptions () →
        Logic.meaning GeoLean.Proof.Program.atomMeaning checked.root.node.claim ()) := by
  obtain ⟨checked, accepted, _⟩ := rebind_preserves_original_graph_request_and_proof
  exact ⟨checked, accepted, GeoLean.Language.ProofProgram.selected_root_rebound
    checked (retainedDigestProvider_agrees checked.requests)⟩

private def changedPacketProvider (preimage : List UInt8) : String :=
  if preimage = Canonical.candidate valid then
    "sha256:0000000000000000000000000000000000000000000000000000000000000000"
  else hash preimage

theorem changed_digest_provider_changes_only_original_packet :
    changedPacketProvider (Canonical.candidate valid) =
      "sha256:0000000000000000000000000000000000000000000000000000000000000000" ∧
    (∀ preimage, preimage ≠ Canonical.candidate valid →
      changedPacketProvider preimage = hash preimage) := by
  constructor
  · simp [changedPacketProvider]
  · intro preimage different
    simp [changedPacketProvider, different]

theorem changed_digest_for_original_packet_is_refused :
    (replay changedPacketProvider (Canonical.candidate valid)
      (Canonical.candidate (closedRequest validPin)) {} 4096 32 256 [] []).isNone = true := by
  decide +kernel

#print axioms separate_root_preserves_closed_effect
#print axioms selected_context_is_required
#print axioms dropped_assumption_refused
#print axioms changed_selector_refused
#print axioms unused_wrong_context_refused
#print axioms stale_digest_preimage_refused
#print axioms rebind_preserves_original_graph_request_and_proof
#print axioms rebound_confirms_original_identities_and_denotation
#print axioms changed_digest_provider_changes_only_original_packet
#print axioms changed_digest_for_original_packet_is_refused

end GeoLean.ProofProgramScopeFixture
