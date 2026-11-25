import GeoLean.Proof.Replay
import GeoLean.Wire.CanonicalSource

namespace GeoLean.Language.ProofProgram

open GeoLean.Proof GeoLean.Wire GeoLean.Wire.Graph
open GeoLean.Scientific.Shared

private theorem checked_root_and_inventory {hash packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Replay.Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs) :
    checked.view.raw.roots[checked.request.index]? = some checked.request.reference ∧
    checked.view.selected.root = checked.request.reference ∧
    checked.view.inventory.declarations.length + checked.view.inventory.nodes.length =
      checked.view.raw.entries.length := by
  obtain ⟨value, _, _, decoded⟩ := checked.source_meaning.1
  simp [Replay.view?, Option.bind_eq_some_iff] at decoded
  obtain ⟨raw, _, selected, selectedRoot, inventory, _, admitted⟩ := decoded
  rw [← admitted.2]
  have originalSelection := Source.selectRoot_source selectedRoot
  exact ⟨originalSelection.1, originalSelection.2.1, admitted.1⟩

/-- Replay reconstructs the selected graph root and its claim from the original
packet and the separate typed request. The root denotes its actual claim under
the assumptions selected by the request. -/
theorem selected_root_denotation {hash packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Replay.Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs) :
    (∃ program, Grammar.ByteDocument packet program ∧ Grammar.Admissible limits packet program ∧
      Replay.view? bits formulaFuel graphFuel checked.request program = some checked.view) ∧
    (∃ request, Grammar.ByteDocument requestBytes request ∧ Grammar.Admissible limits requestBytes request ∧
      Source.request? bits formulaFuel request = some checked.request) ∧
    checked.view.raw.roots[checked.request.index]? = some checked.request.reference ∧
    checked.view.selected.root = checked.request.reference ∧
    checked.root.node.reference = checked.request.reference ∧
    checked.root.node.claim = checked.request.claim ∧
    (∀ id, id ∈ checked.root.node.assumptions ↔ id ∈ checked.request.assumptions) ∧
    hash packet = checked.request.source ∧
    (Logic.holds Program.atomMeaning (Program.assumption checked.view.selected.declarations)
      checked.request.assumptions () →
      Logic.meaning Program.atomMeaning checked.root.node.claim ()) := by
  obtain ⟨program, request, _⟩ := checked.source_meaning
  obtain ⟨index, selected, _⟩ := checked_root_and_inventory checked
  refine ⟨program, request, index, selected, checked.root.exact_reference, checked.root.exact_claim,
    checked.root.effects, checked.bound_identities.1, ?_⟩
  rw [checked.root.exact_claim]
  exact checked.sound

/-- An alternative digest provider can justify the same original selected
claim when it agrees on every full preimage retained by the replay. -/
theorem selected_root_rebound {hash replacement : List UInt8 → String}
    {packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Replay.Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs)
    (agree : ∀ entry ∈ checked.requests, replacement entry.preimage = hash entry.preimage) :
    replacement packet = checked.request.source ∧
    (∀ entry ∈ checked.view.raw.entries,
      replacement (Canonical.hashPreimage (Canonical.candidate entry.envelope)) = entry.reference) ∧
    (Logic.holds Program.atomMeaning (Program.assumption checked.view.selected.declarations)
      checked.request.assumptions () →
      Logic.meaning Program.atomMeaning checked.root.node.claim ()) := by
  let rebound := checked.rebindHash agree
  obtain ⟨_, _, _, _, _, _, _, _, sound⟩ := selected_root_denotation rebound
  exact ⟨rebound.bound_identities.1, rebound.bound_identities.2, sound⟩

/-- An accepted proof-program object and the byte ingress of its canonical
encoding have the same normalized value, limits and domain-specific preimages. -/
theorem object_ingress_preserves_preimages {value : Value} {limits : Limits} {bytes : List UInt8}
    (keys : Canonical.WellKeyed value)
    (encoded : Canonical.canonicalEncodeFast value limits = .ok bytes) :
    ∃ reopened : Canonical.CheckedSource bytes limits,
      Canonical.checkSource bytes limits = .ok reopened ∧
      reopened.value = Canonical.normalize value ∧ reopened.canonical = bytes ∧
      (∀ domain, reopened.preimage domain = domain.preimage bytes) ∧
      (∀ left right, reopened.preimage left = right.preimage bytes ↔ left = right) := by
  obtain ⟨reopened, accepted, valueExact, bytesExact⟩ :=
    Canonical.checkSource_of_canonicalEncodeFast keys encoded
  have preimage (domain : Canonical.DigestDomain) :
      reopened.preimage domain = domain.preimage bytes :=
    congrArg domain.preimage bytesExact
  refine ⟨reopened, accepted, valueExact, bytesExact, preimage, ?_⟩
  intro left right
  rw [preimage left]
  constructor
  · exact Canonical.DigestDomain.of_preimage_eq
  · rintro rfl
    rfl

/-- A closed solver-and-mean root keeps the original selector, proof bytes,
digest preimages and checked inventory. Its two denotations keep the premises
internal to the selected scientific atoms. -/
theorem closed_solver_mean_root {hash packet requestBytes limits bits formulaFuel graphFuel inputs}
    (checked : Replay.Checked hash packet requestBytes limits bits formulaFuel graphFuel inputs)
    {solver : GeoLean.General.LinearSystem.Claim} {mean : GeoLean.Statistics.BoundedIIDSource.Claim}
    (claim : checked.request.claim = .conjunction (.atom (.solver solver)) (.atom (.mean mean)))
    (closed : checked.request.assumptions = []) :
    (∃ program, Grammar.ByteDocument packet program ∧ Grammar.Admissible limits packet program ∧
      Replay.view? bits formulaFuel graphFuel checked.request program = some checked.view) ∧
    (∃ request, Grammar.ByteDocument requestBytes request ∧ Grammar.Admissible limits requestBytes request ∧
      Source.request? bits formulaFuel request = some checked.request) ∧
    checked.view.raw.roots[checked.request.index]? = some checked.request.reference ∧
    checked.view.selected.root = checked.request.reference ∧
    checked.root.node.reference = checked.request.reference ∧
    checked.root.node.claim = .conjunction (.atom (.solver solver)) (.atom (.mean mean)) ∧
    checked.root.node.assumptions = [] ∧
    hash packet = checked.request.source ∧
    Replay.hashRequests packet checked.request checked.view.raw inputs = some checked.requests ∧
    HashesConfirmed hash checked.requests ∧
    checked.view.inventory.declarations.length + checked.view.inventory.nodes.length =
      checked.view.raw.entries.length ∧
    (Program.buildNodes checked.view.inventory.declarations inputs checked.leaves
      checked.view.inventory.nodes []).isSome = true ∧
    solver.denotation ∧ mean.coverage := by
  obtain ⟨program, request, hashes⟩ := checked.source_meaning
  obtain ⟨index, root, complete⟩ := checked_root_and_inventory checked
  have noEffects : checked.root.node.assumptions = [] := by
    cases effects : checked.root.node.assumptions with
    | nil => rfl
    | cons id rest =>
      have member : id ∈ checked.root.node.assumptions := by simp [effects]
      have requested := (checked.root.effects id).mp member
      simp [closed] at requested
  have holds : Logic.holds Program.atomMeaning (Program.assumption checked.view.selected.declarations)
      checked.request.assumptions () := by simp [Logic.holds, closed]
  have denotation := checked.sound holds
  rw [claim] at denotation
  exact ⟨program, request, index, root, checked.root.exact_reference, checked.root.exact_claim.trans claim,
    noEffects, checked.bound_identities.1, checked.exact_preimages, hashes, complete, checked.inventory_valid,
    denotation⟩

#print axioms selected_root_denotation
#print axioms selected_root_rebound
#print axioms object_ingress_preserves_preimages
#print axioms closed_solver_mean_root

end GeoLean.Language.ProofProgram
