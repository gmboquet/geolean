import GeoLean.Proof.ControlledStudy

/-! Bind the controlled-study graph and each of its proof artifacts to the
verifier's selected originals before applying the mathematical rules. -/
namespace GeoLean.Proof.ControlledStudyOriginals

open GeoLean.Wire GeoLean.Wire.Graph GeoLean.Proof.ControlledStudy

structure ProofPins where
  source : String
  object : String

structure Selection where
  study : ControlledStudy.Selection
  graph : String
  rootRequest : String
  proofs : Branch → ProofPins

structure BranchFiles where
  request : List UInt8
  source : List UInt8
  object : List UInt8
  receipt : List UInt8

structure Originals where
  graph : List UInt8
  rootRequest : List UInt8
  branches : Branch → BranchFiles

abbrev Hasher := List UInt8 → String

def Pinned (hash : Hasher) (bytes : List UInt8) (digest : String) : Prop :=
  bytes ≠ [] ∧ digestSyntax digest = true ∧ hash bytes = digest

instance (hash : Hasher) (bytes : List UInt8) (digest : String) : Decidable (Pinned hash bytes digest) := by
  unfold Pinned
  infer_instance

def BranchBound (hash : Hasher) (selected : Selection) (originals : Originals)
    (study : Replayed) (branch : Branch) : Prop :=
  let files := originals.branches branch
  let pins := selected.proofs branch
  let handoff := study.handoffs branch
  Pinned hash files.request handoff.goal.originalRequest ∧
  Pinned hash files.source pins.source ∧
  Pinned hash files.object pins.object ∧
  Pinned hash files.receipt handoff.receipt

instance (hash : Hasher) (selected : Selection) (originals : Originals) (study : Replayed) (branch : Branch) :
    Decidable (BranchBound hash selected originals study branch) := by
  unfold BranchBound
  infer_instance

structure Checked (hash : Hasher) (selected : Selection) (originals : Originals) (limits : Limits)
    (inventory : InventoryWitness) (handoffs : List Handoff) where
  study : Replayed
  graphReplayed : ControlledStudy.replay originals.graph limits selected.study inventory handoffs = some study
  graphPinned : Pinned hash originals.graph selected.graph
  requestPinned : Pinned hash originals.rootRequest selected.rootRequest
  branchesBound : ∀ branch, BranchBound hash selected originals study branch
  objectHashes : ObjectsHashBound hash study.view.packet.objects

/-- `hash` is verifier-owned. Check the entire packet inventory as well as
the original bytes, including entries outside the selected root's view. -/
def replay (hash : Hasher) (selected : Selection) (originals : Originals) (limits : Limits)
    (inventory : InventoryWitness) (handoffs : List Handoff) :
    Option (Checked hash selected originals limits inventory handoffs) := do
  let .isTrue graphPinned := inferInstanceAs (Decidable (Pinned hash originals.graph selected.graph)) | none
  let .isTrue requestPinned := inferInstanceAs (Decidable (Pinned hash originals.rootRequest selected.rootRequest)) | none
  match graphReplayed : ControlledStudy.replay originals.graph limits selected.study inventory handoffs with
  | none => none
  | some study =>
    let .isTrue branchesBound :=
      inferInstanceAs (Decidable (∀ branch, BranchBound hash selected originals study branch)) | none
    let requests := hashRequests study.view.packet.objects
    if measured : (requests.all fun req => hash req.preimage == req.declaredDigest) = true then
      have confirmed : HashesConfirmed hash requests :=
        fun req member => beq_iff_eq.mp (List.all_eq_true.mp measured req member)
      some ⟨study, graphReplayed, graphPinned, requestPinned, branchesBound,
        (hashRequests_iff hash study.view.packet.objects).mp confirmed⟩
    else none

theorem Checked.source_meaning {hash selected originals limits inventory handoffs}
    (checked : Checked hash selected originals limits inventory handoffs) :
    ControlledStudy.Bound selected.study checked.study.view checked.study.handoffs ∧
    Pinned hash originals.graph selected.graph ∧ Pinned hash originals.rootRequest selected.rootRequest ∧
    (∀ branch, BranchBound hash selected originals checked.study branch) ∧
    ObjectsHashBound hash checked.study.view.packet.objects :=
  ⟨(ControlledStudy.replay_sound checked.graphReplayed).2, checked.graphPinned, checked.requestPinned,
    checked.branchesBound, checked.objectHashes⟩

/-- The mathematical profile supplies proofs about these exact branch files
and a rule interpreting the selected root request. -/
theorem Checked.compose {hash selected originals limits inventory handoffs}
    (checked : Checked hash selected originals limits inventory handoffs)
    (meaning : Branch → BranchFiles → Handoff → Prop)
    (proofs : Rules fun branch => meaning branch (originals.branches branch) (checked.study.handoffs branch))
    (rootMeaning : ControlledStudy.Selection → List UInt8 → Prop)
    (conclude : (∀ branch, meaning branch (originals.branches branch) (checked.study.handoffs branch)) →
      rootMeaning selected.study originals.rootRequest) : rootMeaning selected.study originals.rootRequest :=
  conclude proofs.all

#print axioms Checked.source_meaning
#print axioms Checked.compose

end GeoLean.Proof.ControlledStudyOriginals
