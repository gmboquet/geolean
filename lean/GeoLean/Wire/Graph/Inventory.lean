import GeoLean.Wire.Graph.RootGraph
import GeoLean.Wire.Graph.AttachmentBinding
namespace GeoLean.Wire.Graph

/-- Bundle inventory is a union over declared roots. It intentionally uses digest
    reachability; typed/cyclic dependency failures are checked for each selected
    root, so an unrelated root's semantic failure is not a hidden obligation. -/
def DigestEdge (entries : List Entry) (a b : String) : Prop :=
  ∃ parent r, findEntry entries a=some parent ∧ ReferenceNode parent.object.payload (refValue r) ∧ RefValid r ∧ r.digest=b

inductive DigestWalk (entries : List Entry) : String → String → Nat → Prop
  | refl {key : String} {entry : Entry} (found : findEntry entries key=some entry) : DigestWalk entries key key 0
  | step {a b c : String} {n : Nat} (edge : DigestEdge entries a b) (tail : DigestWalk entries b c n) : DigestWalk entries a c (n+1)

def followDigestPath (entries : List Entry) (start : String) : List String → Option String
  | [] => match findEntry entries start with | none => none | some _ => some start
  | next::tail => do
    let parent ← findEntry entries start
    let refs ← scanRefs parent.object.payload
    if next ∈ refs.map Ref.digest then followDigestPath entries next tail else none

theorem followDigestPath_eq_of_findEntry {first second : List Entry}
    (resolved : ∀ digest, findEntry first digest = findEntry second digest)
    (start : String) (path : List String) :
    followDigestPath first start path = followDigestPath second start path := by
  induction path generalizing start with
  | nil => simp [followDigestPath, resolved]
  | cons next tail ih => simp [followDigestPath, resolved, ih]

theorem followDigestPath_sound {entries : List Entry} {start target : String} {path : List String}
    (h : followDigestPath entries start path=some target) : DigestWalk entries start target path.length := by
  induction path generalizing start target with
  | nil =>
    cases found : findEntry entries start with
    | none => simp [followDigestPath,found] at h
    | some entry =>
      have same : start=target := by simpa [followDigestPath,found] using h
      subst target; exact DigestWalk.refl found
  | cons next tail ih =>
    cases parent : findEntry entries start with
    | none => simp [followDigestPath,parent] at h
    | some entry =>
      cases refs : scanRefs entry.object.payload with
      | none => simp [followDigestPath,parent,refs] at h
      | some values =>
        by_cases member : next ∈ values.map Ref.digest
        · have condition := member
          simp only [List.mem_map] at condition
          have rest : followDigestPath entries next tail=some target := by simpa [followDigestPath,parent,refs,condition] using h
          obtain ⟨r,located,same⟩ := List.mem_map.mp member
          have facts := scanRefs_sound refs r located
          exact DigestWalk.step ⟨entry,r,parent,facts.1,facts.2,same⟩ (ih rest)
        · have condition := member
          simp only [List.mem_map] at condition
          simp [followDigestPath,parent,refs,condition] at h

structure InventoryWitness where
  paths : List (String × (Nat × List String))
  deriving Repr, DecidableEq

def lookupInventory : List (String × (Nat × List String)) → String → Option (Nat × List String)
  | [], _ => none
  | (key,value)::tail, target => if key=target then some value else lookupInventory tail target

def InventoryPathOK (packet : Packet) (w : InventoryWitness) (entry : Entry) : Prop :=
  match lookupInventory w.paths entry.digest with
  | none => False
  | some (index,path) => match packet.roots[index]? with
    | none => False
    | some root => followDigestPath packet.objects root.digest path=some entry.digest

instance (p : Packet) (w : InventoryWitness) (e : Entry) : Decidable (InventoryPathOK p w e) := by
  unfold InventoryPathOK
  cases lookupInventory w.paths e.digest with
  | none => infer_instance
  | some pair => cases pair with
    | mk index path =>
      dsimp only
      cases p.roots[index]? <;> dsimp only <;> infer_instance

def InventoryConditions (p : Packet) (w : InventoryWitness) : Prop :=
  PacketValid p ∧ UniqueEntries p.objects ∧ AttachmentsBound p ∧ ∀ e ∈ p.objects, InventoryPathOK p w e

instance (p : Packet) (w : InventoryWitness) : Decidable (InventoryConditions p w) := by
  unfold InventoryConditions
  infer_instance

def checkInventory (p : Packet) (w : InventoryWitness) : Bool := decide (InventoryConditions p w)

def DeclaredReachable (p : Packet) (digest : String) : Prop :=
  ∃ (index : Nat) (root : Ref) (n : Nat), p.roots[index]?=some root ∧ DigestWalk p.objects root.digest digest n

theorem checkInventory_iff (p : Packet) (w : InventoryWitness) : checkInventory p w=true ↔ InventoryConditions p w := by
  simp only [checkInventory,decide_eq_true_eq]

theorem checkInventory_eq_of_object_perm (packet : Packet) (objects : List Entry)
    (permutation : packet.objects.Perm objects) (witness : InventoryWitness) :
    checkInventory {packet with objects := objects} witness = checkInventory packet witness := by
  have uniqueEquiv : UniqueEntries packet.objects ↔ UniqueEntries objects :=
    (permutation.map Entry.digest).nodup_iff
  by_cases unique : UniqueEntries packet.objects
  · have resolved := findEntry_eq_of_perm permutation unique
    have path (entry : Entry) : InventoryPathOK {packet with objects := objects} witness entry ↔
        InventoryPathOK packet witness entry := by
      simp only [InventoryPathOK, ← followDigestPath_eq_of_findEntry resolved]
    have conditions : InventoryConditions {packet with objects := objects} witness ↔
        InventoryConditions packet witness := by
      simp only [InventoryConditions, packetValid_object_perm packet permutation,
        ← uniqueEquiv, AttachmentsBound, path, ← permutation.mem_iff]
    simp only [checkInventory, conditions]
  · have other : ¬ UniqueEntries objects := fun accepted => unique (uniqueEquiv.mpr accepted)
    simp [checkInventory, InventoryConditions, unique, other]

theorem inventory_no_unused {p : Packet} {w : InventoryWitness} (checked : checkInventory p w=true)
    {entry : Entry} (member : entry ∈ p.objects) : DeclaredReachable p entry.digest := by
  have bound := (checkInventory_iff p w).mp checked
  have path := bound.2.2.2 entry member
  unfold InventoryPathOK at path
  cases found : lookupInventory w.paths entry.digest with
  | none => simp [found] at path
  | some pair =>
    obtain ⟨index,steps⟩ := pair
    cases rootFound : p.roots[index]? with
    | none => simp [found,rootFound] at path
    | some root =>
      have followed : followDigestPath p.objects root.digest steps=some entry.digest := by simpa only [found,rootFound] using path
      exact ⟨index,root,steps.length,rootFound,followDigestPath_sound followed⟩

theorem inventory_no_duplicate_digests {p : Packet} {w : InventoryWitness} (checked : checkInventory p w=true) :
    (p.objects.map Entry.digest).Nodup := ((checkInventory_iff p w).mp checked).2.1

#print axioms followDigestPath_sound
#print axioms checkInventory_iff
#print axioms inventory_no_unused
#print axioms inventory_no_duplicate_digests
end GeoLean.Wire.Graph
