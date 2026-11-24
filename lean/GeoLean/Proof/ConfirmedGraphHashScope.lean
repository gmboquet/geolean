import GeoLean.Wire.Graph.ConfirmedRoot

/-! Whole-inventory confirmation for the original typed graph. The selected
root view describes one closure, while the verifier authenticates the exact
preimages of all submitted objects. -/

namespace GeoLean.Proof.ConfirmedGraphHashScope

open GeoLean.Wire GeoLean.Wire.Graph

theorem confirmation_iff {hash bytes limits selector inventory depth packet}
    (decoded : decodePacketBytes bytes limits = .ok packet) :
    (∃ root, confirmPacketRoot hash bytes limits selector inventory depth = .ok root) ↔
      InventoryConditions packet inventory ∧ AdmissibleRoot packet selector depth ∧
        HashesConfirmed hash (hashRequests packet.objects) := by
  constructor
  · rintro ⟨root, _⟩
    obtain ⟨origin, inventoryValid, admissible, _, hashes⟩ := root.source
    have same : root.view.packet = packet := Except.ok.inj (origin.symm.trans decoded)
    rw [same] at inventoryValid admissible hashes
    exact ⟨inventoryValid, admissible, (hashRequests_iff _ _).mpr hashes⟩
  · rintro ⟨inventoryValid, admissible, hashes⟩
    exact confirmPacketRoot_complete decoded inventoryValid admissible ((hashRequests_iff _ _).mp hashes)

/-- Agreement is needed on the original packet's full request roster. The
    selected closure and its exact view then survive the independent recheck. -/
theorem recheck_agreeing_hash {first second bytes limits selector inventory depth}
    (root : ConfirmedRoot first bytes limits selector inventory depth)
    (agreement : ∀ request ∈ hashRequests root.view.packet.objects,
      first request.preimage = second request.preimage) :
    ∃ replayed, confirmPacketRoot second bytes limits selector inventory depth = .ok replayed ∧
      replayed.view = root.view := by
  obtain ⟨decoded, inventoryValid, admissible, _, hashes⟩ := root.source
  have firstChecked := (hashRequests_iff _ _).mpr hashes
  have secondChecked : HashesConfirmed second (hashRequests root.view.packet.objects) := fun request member =>
    (agreement request member).symm.trans (firstChecked request member)
  obtain ⟨replayed, exactReplay⟩ := (confirmation_iff decoded).mpr ⟨inventoryValid, admissible, secondChecked⟩
  exact ⟨replayed, exactReplay, Except.ok.inj (replayed.checked.symm.trans root.checked)⟩

theorem refuse_unmatched_request {hash bytes limits selector inventory depth packet}
    (decoded : decodePacketBytes bytes limits = .ok packet)
    {request : HashRequest} (member : request ∈ hashRequests packet.objects)
    (mismatch : hash request.preimage ≠ request.declaredDigest) :
    ¬ ∃ root, confirmPacketRoot hash bytes limits selector inventory depth = .ok root := by
  intro confirmed
  have hashes := ((confirmation_iff decoded).mp confirmed).2.2
  exact mismatch (hashes request member)

#print axioms confirmation_iff
#print axioms recheck_agreeing_hash
#print axioms refuse_unmatched_request

end GeoLean.Proof.ConfirmedGraphHashScope
