import GeoLean.Proof.Source
import GeoLean.Wire.Graph.ReferenceBinding

namespace GeoLean.Proof.Replay
open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Wire.Graph
open GeoLean.Proof.Program GeoLean.Proof.Source
open GeoLean.Scientific.Shared

structure View where
  raw : Raw
  selected : Selected
  inventory : State

/-- Resolve every declared root with the same rule and reference decoders. The
    inventory must account for every entry, including mathematical declarations. -/
def view? (bits formulaFuel graphFuel : Nat) (request : Request) (value : Value) : Option View := do
  let raw ← raw? value
  let selected ← selectRoot bits formulaFuel graphFuel request raw
  let inventory ← raw.roots.foldlM
    (fun state root => visit bits formulaFuel graphFuel raw root state) ⟨[],[]⟩
  if inventory.declarations.length + inventory.nodes.length = raw.entries.length then
    some ⟨raw, selected, inventory⟩
  else none

private def attachmentRequests (raw : Raw) (inputs : List Blob) : Option (List HashRequest) := do
  unless (inputs.map Blob.reference).Perm raw.attachments do none
  raw.attachments.mapM fun ref => do
    let content ← blob inputs ref
    if content.length = ref.bytes then some (HashRequest.mk ref.digest content) else none

private def objectRequest (entry : RawEntry) : HashRequest :=
  ⟨entry.reference, Canonical.hashPreimage (Canonical.candidate entry.envelope)⟩

/-- Packet and attachments use raw bytes. Each object uses its canonical envelope
    with the historical content-addressing domain. -/
def hashRequests (packet : List UInt8) (request : Request) (raw : Raw) (inputs : List Blob) :
    Option (List HashRequest) :=
  (attachmentRequests raw inputs).map fun attachments =>
    ⟨request.source, packet⟩ :: raw.entries.map objectRequest ++ attachments

structure Checked (hash : List UInt8 → String) (packet requestBytes : List UInt8) (limits : Limits)
    (bits formulaFuel graphFuel : Nat) (inputs : List Blob) where
  request : Request
  view : View
  request_decoded : decodeBytes (request? bits formulaFuel) requestBytes limits = some request
  view_decoded : decodeBytes (view? bits formulaFuel graphFuel request) packet limits = some view
  requests : List HashRequest
  exact_preimages : hashRequests packet request view.raw inputs = some requests
  hashes : HashesConfirmed hash requests
  leaves : List (Leaf inputs)
  inventory_valid : (buildNodes view.inventory.declarations inputs leaves view.inventory.nodes []).isSome = true
  root : Program.Checked view.selected request inputs

/-- The verifier supplies the hash function and original-byte leaf certificates.
    The packet supplies only digest claims and references. -/
def replay (hash : List UInt8 → String) (packet requestBytes : List UInt8) (limits : Limits)
    (bits formulaFuel graphFuel : Nat) (inputs : List Blob) (leaves : List (Leaf inputs)) :
    Option (Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs) := do
  match request_decoded : decodeBytes (request? bits formulaFuel) requestBytes limits with
  | none => none
  | some request =>
    match view_decoded : decodeBytes (view? bits formulaFuel graphFuel request) packet limits with
    | none => none
    | some view =>
      match exact_preimages : hashRequests packet request view.raw inputs with
      | none => none
      | some requests => do
        if hashes : (requests.all fun req => hash req.preimage == req.declaredDigest) = true then
          if inventory_valid : (buildNodes view.inventory.declarations inputs leaves view.inventory.nodes []).isSome = true then
            let root ← certify view.selected request inputs leaves
            let confirmed : HashesConfirmed hash requests := fun req member =>
              beq_iff_eq.mp (List.all_eq_true.mp hashes req member)
            some ⟨request, view, request_decoded, view_decoded, requests, exact_preimages,
              confirmed, leaves, inventory_valid, root⟩
          else none
        else none

theorem Checked.source_meaning {hash packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs) :
    (∃ p, Grammar.ByteDocument packet p ∧ Grammar.Admissible limits packet p ∧
      view? bits formulaFuel graphFuel checked.request p = some checked.view) ∧
    (∃ r, Grammar.ByteDocument requestBytes r ∧ Grammar.Admissible limits requestBytes r ∧
      request? bits formulaFuel r = some checked.request) ∧
    HashesConfirmed hash checked.requests :=
  ⟨decodeBytes_sound checked.view_decoded, decodeBytes_sound checked.request_decoded, checked.hashes⟩

theorem Checked.sound {hash packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs) :
    Logic.holds Program.atomMeaning (Program.assumption checked.view.selected.declarations)
      checked.request.assumptions () → Logic.meaning Program.atomMeaning checked.request.claim () :=
  checked.root.sound

theorem Checked.bound_identities {hash packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs) :
    hash packet = checked.request.source ∧
      ∀ entry ∈ checked.view.raw.entries,
        hash (Canonical.hashPreimage (Canonical.candidate entry.envelope)) = entry.reference := by
  have exactRequests := checked.exact_preimages
  unfold hashRequests at exactRequests
  cases attachments : attachmentRequests checked.view.raw inputs with
  | none => simp [attachments] at exactRequests
  | some requests =>
    simp only [attachments, Option.map_some, Option.some.injEq] at exactRequests
    constructor
    · exact checked.hashes ⟨checked.request.source, packet⟩ (by rw [← exactRequests]; simp)
    · intro entry member
      have found : objectRequest entry ∈ checked.view.raw.entries.map objectRequest :=
        List.mem_map.mpr ⟨entry, member, rfl⟩
      exact checked.hashes (objectRequest entry) (by rw [← exactRequests]; simp [found])

/-- The typed unit FEM mean retains the original program, request, declarations,
active assumptions and measured preimages used to check the numerical and
statistical branches. Its denotation applies under those same assumptions. -/
theorem Checked.unitFEMMean_root_sound {hash packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs)
    {d : Nat} {claim : GeoLean.Scientific.UnitFEMMean.Claim}
    (requested : checked.request.claim = .atom (.unitFEMMean d claim)) :
    (∃ program, Grammar.ByteDocument packet program ∧ Grammar.Admissible limits packet program ∧
      view? bits formulaFuel graphFuel checked.request program = some checked.view) ∧
    (∃ request, Grammar.ByteDocument requestBytes request ∧ Grammar.Admissible limits requestBytes request ∧
      request? bits formulaFuel request = some checked.request) ∧
    checked.view.raw.roots[checked.request.index]? = some checked.request.reference ∧
    checked.root.node.reference = checked.request.reference ∧
    checked.root.node.claim = .atom (.unitFEMMean d claim) ∧
    (∀ id, id ∈ checked.root.node.assumptions ↔ id ∈ checked.request.assumptions) ∧
    (∃ state, visit bits formulaFuel graphFuel checked.view.raw checked.request.reference ⟨[], []⟩ = some state ∧
      checked.view.selected.declarations = state.declarations ∧
      checked.view.selected.nodes = state.nodes) ∧
    hash packet = checked.request.source ∧
    hashRequests packet checked.request checked.view.raw inputs = some checked.requests ∧
    HashesConfirmed hash checked.requests ∧
    checked.view.inventory.declarations.length + checked.view.inventory.nodes.length =
      checked.view.raw.entries.length ∧
    (buildNodes checked.view.inventory.declarations inputs checked.leaves checked.view.inventory.nodes []).isSome = true ∧
    (Logic.holds Program.atomMeaning (Program.assumption checked.view.selected.declarations)
      checked.request.assumptions () → claim.denotation d) := by
  obtain ⟨program, request, hashes⟩ := checked.source_meaning
  have admittedProgram := program
  obtain ⟨_, _, _, decoded⟩ := admittedProgram
  simp [view?, Option.bind_eq_some_iff] at decoded
  obtain ⟨raw, _, selected, selectedRoot, inventory, _, admitted⟩ := decoded
  obtain ⟨originalIndex, _, originalSelection⟩ := Source.selectRoot_source selectedRoot
  have selectedInventory : checked.view = ⟨raw, selected, inventory⟩ := admitted.2.symm
  refine ⟨program, request, ?_, checked.root.exact_reference, checked.root.exact_claim.trans requested,
    checked.root.effects, ?_, checked.bound_identities.1, checked.exact_preimages, hashes, ?_,
    checked.inventory_valid, ?_⟩
  · simpa only [selectedInventory] using originalIndex
  · simpa only [selectedInventory] using originalSelection
  · simpa only [selectedInventory] using admitted.1
  · intro active
    have meaning := checked.sound active
    rw [requested] at meaning
    exact meaning

/-- Reuse the checked proof under another digest provider on the same retained preimages. -/
def Checked.rebindHash {hash replacement : List UInt8 → String}
    {packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs)
    (agree : ∀ request ∈ checked.requests, replacement request.preimage = hash request.preimage) :
    Checked replacement packet requestBytes limits bits formulaFuel graphFuel inputs where
  request := checked.request
  view := checked.view
  request_decoded := checked.request_decoded
  view_decoded := checked.view_decoded
  requests := checked.requests
  exact_preimages := checked.exact_preimages
  hashes := fun request member => (agree request member).trans (checked.hashes request member)
  leaves := checked.leaves
  inventory_valid := checked.inventory_valid
  root := checked.root

theorem Checked.rebound_sound {hash replacement : List UInt8 → String}
    {packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs)
    (agree : ∀ request ∈ checked.requests, replacement request.preimage = hash request.preimage) :
    Logic.holds Program.atomMeaning (Program.assumption checked.view.selected.declarations)
      checked.request.assumptions () → Logic.meaning Program.atomMeaning checked.request.claim () :=
  (checked.rebindHash agree).sound

#print axioms Checked.rebound_sound
#print axioms Checked.unitFEMMean_root_sound

end GeoLean.Proof.Replay
