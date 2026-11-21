import GeoLean.Wire.Graph.GeneratedView
import Mathlib.Tactic.DeriveFintype

/-! Selected-root binding for the eight formal branches of the controlled study.
Bindings describe original requests and receipt links. A composed proposition
also requires the proof rules for the selected mathematical profile. -/
namespace GeoLean.Proof.ControlledStudy

open GeoLean.Wire GeoLean.Wire.Graph

inductive Branch where
  | solver | dynamics | chronology | fossil | forward | inverse | identification | coverage
  deriving Repr, DecidableEq, Fintype

def Branch.roster : List Branch :=
  [.solver, .dynamics, .chronology, .fossil, .forward, .inverse, .identification, .coverage]

def Branch.name : Branch → String
  | .solver => "solver_fem"
  | .dynamics => "coupled_dynamics"
  | .chronology => "chronology"
  | .fossil => "fossil_likelihood"
  | .forward => "forward_uq"
  | .inverse => "inverse_uq"
  | .identification => "identification"
  | .coverage => "statistical_coverage"

/-- Direct obligations selected by the controlled-study branch DAG. -/
def Branch.predecessors : Branch → List Branch
  | .solver => []
  | .dynamics => [.solver]
  | .chronology => [.dynamics]
  | .fossil => [.chronology]
  | .forward => [.dynamics, .chronology]
  | .inverse => [.dynamics, .fossil]
  | .identification => [.forward, .inverse]
  | .coverage => [.forward, .inverse, .identification]

structure Scope where
  candidate : String
  protocol : String
  law : String
  target : String
  environment : String
  trustSnapshot : String
  deriving DecidableEq

structure Goal where
  originalRequest : String
  root : Ref
  profile : String
  theoremName : String
  deriving DecidableEq

/-- The verifier supplies the scope and goal table from its selected
candidate, original requests and proof profile. -/
structure Selection where
  scope : Scope
  composedRoot : RootSelector
  goal : Branch → Goal

structure Handoff where
  branch : Branch
  scope : Scope
  goal : Goal
  receipt : String
  upstream : List (Branch × String)
  deriving DecidableEq

private def table? : List Handoff → Option (Branch → Handoff)
  | [solver, dynamics, chronology, fossil, forward, inverse, identification, coverage] =>
    some fun
      | .solver => solver
      | .dynamics => dynamics
      | .chronology => chronology
      | .fossil => fossil
      | .forward => forward
      | .inverse => inverse
      | .identification => identification
      | .coverage => coverage
  | _ => none

def upstreamIds (table : Branch → Handoff) (branch : Branch) : List (Branch × String) :=
  branch.predecessors.map fun parent => (parent, (table parent).receipt)

def Edges (view : RootView) (table : Branch → Handoff) (branch : Branch) : Prop :=
  match referenceNeighbors view.entries (table branch).goal.root with
  | none => False
  | some outgoing => branch.predecessors.all (fun parent => outgoing.contains (table parent).goal.root) = true

instance (view : RootView) (table : Branch → Handoff) (branch : Branch) : Decidable (Edges view table branch) := by
  unfold Edges
  split <;> infer_instance

def BranchBound (selected : Selection) (view : RootView) (table : Branch → Handoff) (branch : Branch) : Prop :=
  let row := table branch
  row.branch = branch ∧ row.scope = selected.scope ∧ row.goal = selected.goal branch ∧
    row.goal.root.kind = "certificate" ∧ digestSyntax row.receipt = true ∧
    row.goal.root ∈ view.order ∧ row.upstream = upstreamIds table branch ∧ Edges view table branch

instance (selected : Selection) (view : RootView) (table : Branch → Handoff) (branch : Branch) :
    Decidable (BranchBound selected view table branch) := by
  unfold BranchBound
  infer_instance

def Bound (selected : Selection) (view : RootView) (table : Branch → Handoff) : Prop :=
  (view.selector = selected.composedRoot ∧ selected.composedRoot.expected.kind = "certificate") ∧
  selected.composedRoot.expected ∉ Branch.roster.map (fun branch => (table branch).goal.root) ∧
  (Branch.roster.map fun branch => (table branch).goal.root).Nodup ∧
  (Branch.roster.map fun branch => (table branch).receipt).Nodup ∧
  ∀ branch, BranchBound selected view table branch

instance (selected : Selection) (view : RootView) (table : Branch → Handoff) :
    Decidable (Bound selected view table) := by
  unfold Bound
  infer_instance

def bind (selected : Selection) (view : RootView) (handoffs : List Handoff) : Option (Branch → Handoff) := do
  let table ← table? handoffs
  guard (Bound selected view table)
  return table

theorem bind_sound {selected view handoffs table} (accepted : bind selected view handoffs = some table) :
    Bound selected view table := by
  obtain ⟨candidate, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  by_cases valid : Bound selected view candidate
  · have same : candidate = table := by simpa [guard, valid] using remaining
    exact same ▸ valid
  · simp [guard, valid] at remaining

theorem required_edge {selected view table branch parent} (bound : Bound selected view table)
    (required : parent ∈ Branch.predecessors branch) :
    (parent, (table parent).receipt) ∈ (table branch).upstream ∧
    ∃ outgoing, referenceNeighbors view.entries (table branch).goal.root = some outgoing ∧
      (table parent).goal.root ∈ outgoing := by
  obtain ⟨_, _, _, _, _, _, linked, neighbors⟩ := bound.2.2.2.2 branch
  refine ⟨?_, ?_⟩
  · rw [linked]
    exact List.mem_map.mpr ⟨parent, required, rfl⟩
  · unfold Edges at neighbors
    split at neighbors
    · contradiction
    · rename_i outgoing found
      exact ⟨outgoing, found, List.contains_iff_mem.mp (List.all_eq_true.mp neighbors parent required)⟩

structure Replayed where
  view : RootView
  handoffs : Branch → Handoff

/-- Reconstruct the selected root from the original common graph packet before
checking the branch links. The returned object is a binding result. -/
def replay (original : List UInt8) (limits : Limits) (selected : Selection)
    (inventory : InventoryWitness) (handoffs : List Handoff) : Option Replayed := do
  let view ← (checkGeneratedPacketRoot original limits selected.composedRoot inventory).toOption
  let table ← bind selected view handoffs
  return ⟨view, table⟩

theorem replay_sound {original limits selected inventory handoffs result}
    (accepted : replay original limits selected inventory handoffs = some result) :
    checkGeneratedPacketRoot original limits selected.composedRoot inventory = .ok result.view ∧
    Bound selected result.view result.handoffs := by
  obtain ⟨view, fromBytes, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨table, linked, returned⟩ := Option.bind_eq_some_iff.mp remaining
  cases Option.some.inj returned
  refine ⟨?_, bind_sound linked⟩
  cases checked : checkGeneratedPacketRoot original limits selected.composedRoot inventory with
  | error error => simp [checked, Except.toOption] at fromBytes
  | ok decoded =>
    have same : decoded = view := by simpa [checked, Except.toOption] using fromBytes
    exact congrArg Except.ok same

/-- The verifier's scientific profile supplies a genuine proof per branch.
Each non-leaf rule takes the checked propositions of its direct predecessors. -/
structure Rules (claim : Branch → Prop) : Prop where
  solver : claim .solver
  dynamics : claim .solver → claim .dynamics
  chronology : claim .dynamics → claim .chronology
  fossil : claim .chronology → claim .fossil
  forward : claim .dynamics → claim .chronology → claim .forward
  inverse : claim .dynamics → claim .fossil → claim .inverse
  identification : claim .forward → claim .inverse → claim .identification
  coverage : claim .forward → claim .inverse → claim .identification → claim .coverage

theorem Rules.all {claim : Branch → Prop} (rules : Rules claim) : ∀ branch, claim branch := by
  have dynamics := rules.dynamics rules.solver
  have chronology := rules.chronology dynamics
  have fossil := rules.fossil chronology
  have forward := rules.forward dynamics chronology
  have inverse := rules.inverse dynamics fossil
  have identification := rules.identification forward inverse
  intro branch
  cases branch
  · exact rules.solver
  · exact dynamics
  · exact chronology
  · exact fossil
  · exact forward
  · exact inverse
  · exact identification
  · exact rules.coverage forward inverse identification

theorem compose {original limits selected inventory handoffs result}
    (accepted : replay original limits selected inventory handoffs = some result)
    (hash : List UInt8 → String) (confirmed : HashesConfirmed hash result.view.requests)
    (meaning : List UInt8 → RootView → Handoff → Prop)
    (proofs : Rules fun branch => meaning original result.view (result.handoffs branch))
    (rootMeaning : List UInt8 → RootView → Selection → Prop)
    (conclude : (∀ branch, meaning original result.view (result.handoffs branch)) →
      rootMeaning original result.view selected) :
    Bound selected result.view result.handoffs ∧ ObjectsHashBound hash result.view.entries ∧
      (∀ branch, meaning original result.view (result.handoffs branch)) ∧
      rootMeaning original result.view selected := by
  obtain ⟨reconstructed, bound⟩ := replay_sound accepted
  obtain ⟨_, _, checked⟩ := checkGeneratedPacketRoot_sound reconstructed
  exact ⟨bound, view_hashes_bind_actual_objects checked hash confirmed, proofs.all, conclude proofs.all⟩

#print axioms bind_sound
#print axioms required_edge
#print axioms replay_sound
#print axioms Rules.all
#print axioms compose

end GeoLean.Proof.ControlledStudy
