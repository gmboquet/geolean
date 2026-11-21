import GeoLean.Wire.Graph.GeneratedView

namespace GeoLean.Wire.Graph

/-- Generate the checked schedule from a canonical listing of the entries.
    The resulting view still records the original decoded packet. -/
def checkOrderedPacketRoot (bytes : List UInt8) (limits : Limits) (selector : RootSelector)
    (inventory : InventoryWitness) (depth : Nat) : Except GraphError RootView :=
  match decodePacketBytes bytes limits with
  | .error cause => .error (.envelope cause)
  | .ok packet =>
    checkDecodedPacketRoot packet selector inventory
      (fun _ => generateRootWitnessFast (sortEntries packet.objects) selector.expected) depth

theorem checkOrderedPacketRoot_sound {bytes limits selector inventory depth view}
    (checked : checkOrderedPacketRoot bytes limits selector inventory depth = .ok view) :
    ∃ witness, checkPacketRoot bytes limits selector inventory witness depth = .ok view := by
  cases decoded : decodePacketBytes bytes limits with
  | error cause => simp [checkOrderedPacketRoot, decoded] at checked
  | ok packet =>
    refine ⟨generateRootWitnessFast (sortEntries packet.objects) selector.expected, ?_⟩
    simpa only [checkOrderedPacketRoot, checkPacketRoot, decoded] using checked

private theorem transportWalk {first second : List Entry} (same : resolve first = resolve second)
    {start finish : Ref} {length : Nat} (path : Walk first start finish length) :
    Walk second start finish length := by
  induction path with
  | refl resolved => exact .refl (by simpa only [← same] using resolved)
  | step edge _ tail => exact .step (by simpa only [Edge, ← same] using edge) tail

private theorem admissible_sorted {packet selector depth} (valid : AdmissibleRoot packet selector depth) :
    AdmissibleRoot {packet with objects := sortEntries packet.objects} selector depth := by
  let sorted := sortEntries packet.objects
  have perm : packet.objects.Perm sorted := (sortEntries_perm packet.objects).symm
  have same : resolve packet.objects = resolve (sortEntries packet.objects) :=
    funext (resolve_eq_of_perm perm valid.unique)
  refine {
    packetValid := (packetValid_object_perm packet perm).mpr valid.packetValid
    unique := (perm.map Entry.digest).nodup_iff.mp valid.unique
    selected := valid.selected
    rootResolved := by simpa only [← same] using valid.rootResolved
    referenceSyntax := ?_
    childrenResolved := ?_
    acyclic := ?_
    withinDepth := ?_ }
  · intro target length path parent resolved
    exact valid.referenceSyntax _ _ (transportWalk same.symm path) parent (by simpa only [same] using resolved)
  · intro parent length path child edge
    simpa only [← same] using valid.childrenResolved _ _ (transportWalk same.symm path) _
      (by simpa only [Edge, same] using edge)
  · intro root length path cycleLength positive cycle
    exact valid.acyclic _ _ (transportWalk same.symm path) _ positive (transportWalk same.symm cycle)
  · intro target length path
    exact valid.withinDepth _ _ (transportWalk same.symm path)

theorem checkOrderedPacketRoot_complete {bytes limits selector inventory depth packet}
    (decoded : decodePacketBytes bytes limits = .ok packet)
    (inventoryValid : InventoryConditions packet inventory) (valid : AdmissibleRoot packet selector depth) :
    ∃ view, checkOrderedPacketRoot bytes limits selector inventory depth = .ok view := by
  let sorted := sortEntries packet.objects
  have checked := checkRoot_generated_fast (admissible_sorted valid)
  rw [checkRoot_eq_of_object_perm packet sorted (sortEntries_perm _).symm] at checked
  obtain ⟨view, accepted⟩ := checkPacketRoot_complete decoded inventoryValid (checkRoot_iff.mp checked).1
  exact ⟨view, by simpa only [checkOrderedPacketRoot, checkPacketRoot, decoded] using accepted⟩

inductive ConfirmedRootError where
  | graph (cause : GraphError)
  | hashMismatch
  deriving Repr, DecidableEq

structure ConfirmedRoot (hash : List UInt8 → String) (bytes : List UInt8) (limits : Limits)
    (selector : RootSelector) (inventory : InventoryWitness) (depth : Nat) where
  view : RootView
  checked : checkOrderedPacketRoot bytes limits selector inventory depth = .ok view
  objectHashes : ObjectsHashBound hash view.packet.objects

private def checkObjectHashes (hash : List UInt8 → String) (entries : List Entry) : Bool :=
  (hashRequests entries).all fun request => hash request.preimage == request.declaredDigest

private theorem checkObjectHashes_iff (hash : List UInt8 → String) (entries : List Entry) :
    checkObjectHashes hash entries = true ↔ ObjectsHashBound hash entries := by
  rw [← hashRequests_iff]
  simp only [checkObjectHashes, List.all_eq_true, beq_iff_eq, HashesConfirmed]

private def confirmCheckedRoot (hash : List UInt8 → String) {bytes limits selector inventory depth}
    (result : Except GraphError RootView)
    (checked : checkOrderedPacketRoot bytes limits selector inventory depth = result) :
    Except ConfirmedRootError (ConfirmedRoot hash bytes limits selector inventory depth) :=
  match result with
  | .error cause => .error (.graph cause)
  | .ok view =>
    if valid : checkObjectHashes hash view.packet.objects = true then
      .ok ⟨view, checked, (checkObjectHashes_iff _ _).mp valid⟩
    else .error .hashMismatch

/-- Reconstruct the graph from the packet and check the digest of every
    supplied object using the verifier's hash function and exact preimages. -/
def confirmPacketRoot (hash : List UInt8 → String) (bytes : List UInt8) (limits : Limits)
    (selector : RootSelector) (inventory : InventoryWitness) (depth : Nat := 4096) :
    Except ConfirmedRootError (ConfirmedRoot hash bytes limits selector inventory depth) :=
  confirmCheckedRoot hash (checkOrderedPacketRoot bytes limits selector inventory depth) rfl

theorem ConfirmedRoot.source {hash bytes limits selector inventory depth}
    (root : ConfirmedRoot hash bytes limits selector inventory depth) :
    decodePacketBytes bytes limits = .ok root.view.packet ∧
      InventoryConditions root.view.packet inventory ∧
      AdmissibleRoot root.view.packet selector depth ∧
      root.view.order.mapM (resolve root.view.packet.objects) = some root.view.entries ∧
      ObjectsHashBound hash root.view.packet.objects := by
  obtain ⟨witness, verified⟩ := checkOrderedPacketRoot_sound root.checked
  have facts := checkPacketRoot_sound verified
  exact ⟨facts.2.1, (checkInventory_iff _ _).mp facts.2.2.1,
    checked_root_admissible facts.2.2.2.1, facts.2.2.2.2.1, root.objectHashes⟩

theorem confirmPacketRoot_complete {hash bytes limits selector inventory depth packet}
    (decoded : decodePacketBytes bytes limits = .ok packet)
    (inventoryValid : InventoryConditions packet inventory) (valid : AdmissibleRoot packet selector depth)
    (hashes : ObjectsHashBound hash packet.objects) :
    ∃ root, confirmPacketRoot hash bytes limits selector inventory depth = .ok root := by
  obtain ⟨view, ordered⟩ := checkOrderedPacketRoot_complete decoded inventoryValid valid
  obtain ⟨_, graph⟩ := checkOrderedPacketRoot_sound ordered
  have same := Except.ok.inj ((checkPacketRoot_sound graph).2.1.symm.trans decoded)
  have confirmed : ObjectsHashBound hash view.packet.objects := by simpa only [same] using hashes
  have accepted (result : Except GraphError RootView)
      (exactGraph : checkOrderedPacketRoot bytes limits selector inventory depth = result)
      (viewExact : result = .ok view) : ∃ root, confirmCheckedRoot hash result exactGraph = .ok root := by
    revert exactGraph
    rw [viewExact]
    intro exactGraph
    refine ⟨⟨view, exactGraph, confirmed⟩, ?_⟩
    simp [confirmCheckedRoot, (checkObjectHashes_iff _ _).mpr confirmed]
  exact accepted _ rfl ordered

/-- The schedule, resolved entries and selected hash requests are invariant
    under permutations of the stored objects. Each source keeps its own bytes. -/
theorem checkOrderedPacketRoot_permuted {bytes otherBytes limits selector inventory depth packet objects}
    (original : decodePacketBytes bytes limits = .ok packet)
    (reordered : decodePacketBytes otherBytes limits = .ok {packet with objects := objects})
    (permutation : packet.objects.Perm objects) :
    (checkOrderedPacketRoot bytes limits selector inventory depth).map (fun view => (view.order, view.entries, view.requests)) =
      (checkOrderedPacketRoot otherBytes limits selector inventory depth).map (fun view => (view.order, view.entries, view.requests)) := by
  unfold checkOrderedPacketRoot checkDecodedPacketRoot
  simp only [original,reordered,checkInventory_eq_of_object_perm packet objects permutation inventory]
  by_cases checked : checkInventory packet inventory = true
  · have unique := ((checkInventory_iff _ _).mp checked).2.1
    have resolved : resolve packet.objects = resolve objects := funext (resolve_eq_of_perm permutation unique)
    simp only [checked,if_true,← sortEntries_eq_of_perm unique permutation,
      checkRoot_eq_of_object_perm packet objects permutation, ← resolved]
    cases checkRoot packet selector (generateRootWitnessFast (sortEntries packet.objects) selector.expected) depth with
    | none => rfl
    | some order => cases resolvedEntries : order.mapM (resolve packet.objects) <;>
        simp [resolvedEntries, Except.map]
  · simp [checked, Except.map]

private theorem confirmCheckedRoot_summary {hash bytes limits selector inventory depth packet result}
    (checked : checkOrderedPacketRoot bytes limits selector inventory depth = result)
    (decoded : decodePacketBytes bytes limits = .ok packet) :
    (confirmCheckedRoot hash result checked).map
        (fun root => (root.view.order, root.view.entries, root.view.requests)) =
      match result.map (fun view => (view.order, view.entries, view.requests)) with
      | .error cause => .error (.graph cause)
      | .ok closure => if checkObjectHashes hash packet.objects then .ok closure else .error .hashMismatch := by
  cases result with
  | error cause => rfl
  | ok view =>
    obtain ⟨_, original⟩ := checkOrderedPacketRoot_sound checked
    have same := Except.ok.inj ((checkPacketRoot_sound original).2.1.symm.trans decoded)
    by_cases hashes : checkObjectHashes hash view.packet.objects = true
    · simp [confirmCheckedRoot, Except.map, ← same, hashes]
    · simp [confirmCheckedRoot, Except.map, ← same, hashes]

theorem confirmPacketRoot_permuted {hash bytes otherBytes limits selector inventory depth packet objects}
    (original : decodePacketBytes bytes limits = .ok packet)
    (reordered : decodePacketBytes otherBytes limits = .ok {packet with objects := objects})
    (permutation : packet.objects.Perm objects) :
    (confirmPacketRoot hash bytes limits selector inventory depth).map
      (fun root => (root.view.order, root.view.entries, root.view.requests)) =
    (confirmPacketRoot hash otherBytes limits selector inventory depth).map
      (fun root => (root.view.order, root.view.entries, root.view.requests)) := by
  have hashes : checkObjectHashes hash packet.objects = checkObjectHashes hash objects := by
    apply Bool.eq_iff_iff.mpr
    simp only [checkObjectHashes_iff, ObjectsHashBound, permutation.mem_iff]
  unfold confirmPacketRoot
  rw [confirmCheckedRoot_summary rfl original, confirmCheckedRoot_summary rfl reordered,
    checkOrderedPacketRoot_permuted original reordered permutation]
  simp only [hashes]

end GeoLean.Wire.Graph
