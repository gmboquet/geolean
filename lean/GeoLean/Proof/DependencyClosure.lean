import GeoLean.Proof.DependencyRelations
import Mathlib.Data.List.Basic

/-!
# Checking a finite source-specific dependency closure

A closure contains the paper claim and the nodes needed to justify it.
The validator checks recorded evidence for each listed node and checks
every outgoing edge. Evidence acceptance is supplied by the source and
proof audit. This separates finite reachability from the scientific work
of establishing a node.
-/

namespace GeoLean.Proof.DependencyClosure

open GeoLean.Proof.DependencyRelations

universe u

variable {Node : Type u}

def requires (prerequisites : Node → List Node) (claim prerequisite : Node) : Prop :=
  prerequisite ∈ prerequisites claim

def checkClosedCover [DecidableEq Node] (prerequisites : Node → List Node)
    (covered : List Node) (checked : Node → Bool) (claim : Node) : Bool :=
  covered.contains claim &&
    covered.all (fun node =>
      checked node && (prerequisites node).all (fun prerequisite => covered.contains prerequisite))

theorem checkClosedCover_spec [DecidableEq Node] (prerequisites : Node → List Node)
    (covered : List Node) (checked : Node → Bool) (claim : Node) :
    checkClosedCover prerequisites covered checked claim = true ↔
      claim ∈ covered ∧
        ∀ node ∈ covered, checked node = true ∧
          ∀ prerequisite, requires prerequisites node prerequisite → prerequisite ∈ covered := by
  simp [checkClosedCover, requires]

theorem depends_mem_closed {prerequisites : Node → List Node} {covered : List Node}
    (closed : ∀ node ∈ covered,
      ∀ prerequisite, requires prerequisites node prerequisite → prerequisite ∈ covered)
    {claim prerequisite : Node} (path : Depends (requires prerequisites) claim prerequisite) :
    claim ∈ covered → prerequisite ∈ covered := by
  induction path with
  | direct edge => exact fun h => closed _ h _ edge
  | extend edge _ ih => exact fun h => ih (closed _ h _ edge)

/-- A successful check discharges the root and every reachable prerequisite,
not only the first layer. -/
theorem ready_of_checkClosedCover [DecidableEq Node] {prerequisites : Node → List Node}
    {covered : List Node} {checked : Node → Bool} {claim : Node}
    (h : checkClosedCover prerequisites covered checked claim = true) :
    Ready (requires prerequisites) (fun node => checked node = true) claim := by
  obtain ⟨hclaim, hcovered⟩ := (checkClosedCover_spec prerequisites covered checked claim).1 h
  refine ⟨(hcovered claim hclaim).1, ?_⟩
  intro prerequisite path
  have hclosed : ∀ node ∈ covered,
      ∀ dep, requires prerequisites node dep → dep ∈ covered :=
    fun node hnode => (hcovered node hnode).2
  exact (hcovered prerequisite (depends_mem_closed hclosed path hclaim)).1

private theorem depends_then_edge {prerequisites : Node → List Node}
    {claim mid dependency : Node} (path : Depends (requires prerequisites) claim mid)
    (edge : requires prerequisites mid dependency) :
    Depends (requires prerequisites) claim dependency := by
  induction path with
  | direct first => exact Depends.extend first (Depends.direct edge)
  | extend first _ ih => exact Depends.extend first (ih edge)

/-- On the exact reachable set, the executable check agrees with the
propositional readiness predicate. -/
theorem checkClosedCover_iff_ready_of_exact [DecidableEq Node] {prerequisites : Node → List Node}
    {covered : List Node} {checked : Node → Bool} {claim : Node}
    (hexact : ∀ node, node ∈ covered ↔
      claim = node ∨ Depends (requires prerequisites) claim node) :
    checkClosedCover prerequisites covered checked claim = true ↔
      Ready (requires prerequisites) (fun node => checked node = true) claim := by
  refine ⟨ready_of_checkClosedCover, ?_⟩
  intro hready
  apply (checkClosedCover_spec prerequisites covered checked claim).2
  refine ⟨(hexact claim).2 (Or.inl rfl), ?_⟩
  intro node hnode
  rcases (hexact node).1 hnode with h | path
  · subst node
    exact ⟨hready.1, fun dep hdep => (hexact dep).2 (Or.inr (Depends.direct hdep))⟩
  · exact ⟨hready.2 node path,
      fun dep hdep => (hexact dep).2 (Or.inr (depends_then_edge path hdep))⟩

#print axioms ready_of_checkClosedCover
#print axioms checkClosedCover_iff_ready_of_exact

end GeoLean.Proof.DependencyClosure
