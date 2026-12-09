import Mathlib.Data.Real.Basic

/-!
# Reusable scientific proof dependencies

`Depends` is the transitive dependency relation for a scientific claim.
`Ready` requires a checked claim and every reachable prerequisite. A paper
does not become ready merely because a shared physics lemma exists: its
particular domain, composition, constitutive law, initial/boundary data,
coupling, reduction, and source correspondence must be discharged too.

The relation is independent of any corpus or claimed scientific truth. The
external catalog names candidate edges; only Lean proofs and source evidence
can discharge them for a particular paper.
-/

namespace GeoLean.Proof.DependencyRelations

inductive Layer where
  | fundamentalLaw
  | classicalLimit
  | continuumBalance
  | domainAndComposition
  | constitutiveLaw
  | initialAndBoundaryData
  | coupling
  | approximation
  | numericalMethod
  | observation
  | paperClaim
  deriving DecidableEq, Repr

universe u

inductive Depends {Node : Type u} (requires : Node → Node → Prop) :
    Node → Node → Prop where
  | direct {claim prerequisite : Node} :
      requires claim prerequisite → Depends requires claim prerequisite
  | extend {claim intermediate prerequisite : Node} :
      requires claim intermediate →
      Depends requires intermediate prerequisite →
      Depends requires claim prerequisite

def Ready {Node : Type u} (requires : Node → Node → Prop)
    (discharged : Node → Prop) (claim : Node) : Prop :=
  discharged claim ∧
    ∀ prerequisite, Depends requires claim prerequisite →
      discharged prerequisite

/-- A paper's direct prerequisites and each prerequisite's own closure
suffice to establish the full transitive dependency closure. -/
theorem ready_of_direct_prerequisites
    {Node : Type u} {requires : Node → Node → Prop}
    {discharged : Node → Prop} {claim : Node}
    (claimChecked : discharged claim)
    (directReady : ∀ prerequisite,
      requires claim prerequisite →
        Ready requires discharged prerequisite) :
    Ready requires discharged claim := by
  refine ⟨claimChecked, ?_⟩
  intro prerequisite path
  cases path with
  | direct h => exact (directReady prerequisite h).1
  | extend h tail => exact (directReady _ h).2 prerequisite tail

/-- Any reachable, undischargeable prerequisite prevents a complete claim. -/
theorem missing_prerequisite_prevents_ready
    {Node : Type u} {requires : Node → Node → Prop}
    {discharged : Node → Prop} {claim prerequisite : Node}
    (path : Depends requires claim prerequisite)
    (missing : ¬discharged prerequisite) :
    ¬Ready requires discharged claim := by
  intro hready
  exact missing (hready.2 prerequisite path)

/-- A strictly decreasing rank on direct edges proves that no dependency
cycle can exist, including cycles formed through transitive reuse. -/
theorem depends_rank_lt
    {Node : Type u} {requires : Node → Node → Prop}
    (rank : Node → Nat)
    (directDecreases : ∀ claim prerequisite,
      requires claim prerequisite → rank prerequisite < rank claim)
    {claim prerequisite : Node}
    (path : Depends requires claim prerequisite) :
    rank prerequisite < rank claim := by
  induction path with
  | direct edge => exact directDecreases _ _ edge
  | extend edge _ ih => exact Nat.lt_trans ih (directDecreases _ _ edge)

theorem no_dependency_cycle
    {Node : Type u} {requires : Node → Node → Prop}
    (rank : Node → Nat)
    (directDecreases : ∀ claim prerequisite,
      requires claim prerequisite → rank prerequisite < rank claim)
    (claim : Node) :
    ¬Depends requires claim claim := by
  intro path
  exact Nat.lt_irrefl _ (depends_rank_lt rank directDecreases path)

#print axioms ready_of_direct_prerequisites
#print axioms missing_prerequisite_prevents_ready
#print axioms no_dependency_cycle

end GeoLean.Proof.DependencyRelations
