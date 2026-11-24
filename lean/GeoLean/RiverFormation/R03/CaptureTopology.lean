import GeoLean.General.ScientificTypes
import GeoLean.Wire.Graph.FinitePaths

/-! Directed topology on two independently surveyed snapshots of one mapped
river reach. Positive paths and closed cuts are explicit evidence. -/
namespace GeoLean.RiverFormation.R03.CaptureTopology

open GeoLean.General
open GeoLean.Wire.Graph (VertexPath)

structure Arrow where
  origin : String
  destination : String
  deriving DecidableEq

structure Network where
  vertices : List String
  arrows : List Arrow
  deriving DecidableEq

def Network.Valid (network : Network) : Prop :=
  network.vertices.Nodup ∧ network.arrows.Nodup ∧
    ∀ arrow ∈ network.arrows, arrow.origin ∈ network.vertices ∧ arrow.destination ∈ network.vertices

instance (network : Network) : Decidable network.Valid := by
  unfold Network.Valid
  infer_instance

def Network.edge (network : Network) (origin destination : String) : Prop := ⟨origin, destination⟩ ∈ network.arrows

instance (network : Network) (origin destination : String) : Decidable (network.edge origin destination) := by
  unfold Network.edge
  infer_instance

def Network.follows (network : Network) (target : String) : String → List String → Prop
  | current, [] => current = target ∧ current ∈ network.vertices
  | current, next :: rest => network.edge current next ∧ network.follows target next rest

instance (network : Network) (target current : String) (steps : List String) :
    Decidable (network.follows target current steps) := by
  induction steps generalizing current with
  | nil => unfold Network.follows; infer_instance
  | cons next rest ih =>
    unfold Network.follows
    letI := ih next
    infer_instance

def Network.Reaches (network : Network) (origin destination : String) : Prop :=
  ∃ steps, VertexPath network.edge (· ∈ network.vertices) origin steps destination

theorem Network.follows_sound {network : Network} {origin destination : String} {steps : List String}
    (follows : network.follows destination origin steps) :
    VertexPath network.edge (· ∈ network.vertices) origin steps destination := by
  induction steps generalizing origin with
  | nil =>
    obtain ⟨rfl, present⟩ := follows
    exact .done present
  | cons next rest ih =>
    obtain ⟨first, tail⟩ := follows
    exact .step first (ih tail)

def Network.Closed (network : Network) (cut : List String) : Prop :=
  ∀ arrow ∈ network.arrows, arrow.origin ∈ cut → arrow.destination ∈ cut

instance (network : Network) (cut : List String) : Decidable (network.Closed cut) := by
  unfold Network.Closed
  infer_instance

def Network.Separates (network : Network) (origin destination : String) (cut : List String) : Prop :=
  origin ∈ cut ∧ destination ∉ cut ∧ (∀ vertex ∈ cut, vertex ∈ network.vertices) ∧ network.Closed cut

instance (network : Network) (origin destination : String) (cut : List String) :
    Decidable (network.Separates origin destination cut) := by
  unfold Network.Separates
  infer_instance

private theorem path_stays_in_cut {network : Network} {cut : List String}
    (closed : network.Closed cut) {origin destination : String} {steps : List String}
    (path : VertexPath network.edge (· ∈ network.vertices) origin steps destination)
    (inside : origin ∈ cut) : destination ∈ cut := by
  induction path with
  | done _ => exact inside
  | @step current next _ _ first _ ih => exact ih (closed ⟨current, next⟩ first inside)

theorem Network.closed_cut_excludes_outlet {network : Network} {origin destination : String} {cut : List String}
    (cutReport : network.Separates origin destination cut) : ¬ network.Reaches origin destination := by
  rintro ⟨_, path⟩
  exact cutReport.2.1 (path_stays_in_cut cutReport.2.2.2 path cutReport.1)

structure MappedSupport where
  reach : String
  chart : SourceIndex
  footprint : SourceIndex
  clock : SourceIndex
  deriving DecidableEq

structure Survey where
  survey : SourceIndex
  networkOriginal : SourceIndex
  support : MappedSupport
  atTime : ℚ
  network : Network
  deriving DecidableEq

structure Selection where
  version : String
  request : SourceIndex
  support : MappedSupport
  inlet : String
  oldOutlet : String
  newOutlet : String
  before : Survey
  after : Survey
  deriving DecidableEq

def Selection.roster (selected : Selection) : List String :=
  [selected.inlet, selected.oldOutlet, selected.newOutlet]

def Selection.Valid (selected : Selection) : Prop :=
  selected.version = "geolean-river-r03-capture-topology/1" ∧
    selected.before.support = selected.support ∧ selected.after.support = selected.support ∧
    selected.before.survey.digest ≠ selected.after.survey.digest ∧ selected.before.atTime < selected.after.atTime ∧
    selected.roster.Nodup ∧ selected.before.network.Valid ∧ selected.after.network.Valid ∧
    ∀ vertex ∈ selected.roster, vertex ∈ selected.before.network.vertices ∧ vertex ∈ selected.after.network.vertices

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

structure SwitchWitness where
  beforeOldPath : List String
  beforeNewCut : List String
  afterNewPath : List String
  afterOldCut : List String

def SwitchWitness.Valid (witness : SwitchWitness) (selected : Selection) : Prop :=
  selected.before.network.follows selected.oldOutlet selected.inlet witness.beforeOldPath ∧
    selected.before.network.Separates selected.inlet selected.newOutlet witness.beforeNewCut ∧
    selected.after.network.follows selected.newOutlet selected.inlet witness.afterNewPath ∧
    selected.after.network.Separates selected.inlet selected.oldOutlet witness.afterOldCut

instance (witness : SwitchWitness) (selected : Selection) : Decidable (witness.Valid selected) := by
  unfold SwitchWitness.Valid
  infer_instance

def accepts (selected submitted : Selection) (witness : SwitchWitness) : Bool :=
  decide (submitted = selected ∧ selected.Valid ∧ witness.Valid selected)

theorem checked_outlet_switch {selected submitted : Selection} {witness : SwitchWitness}
    (accepted : accepts selected submitted witness = true) :
    submitted = selected ∧ selected.Valid ∧
      selected.before.network.Reaches selected.inlet selected.oldOutlet ∧
      (¬ selected.before.network.Reaches selected.inlet selected.newOutlet) ∧
      selected.after.network.Reaches selected.inlet selected.newOutlet ∧
      (¬ selected.after.network.Reaches selected.inlet selected.oldOutlet) := by
  obtain ⟨same, alignment, beforeRoute, beforeCut, afterRoute, afterCut⟩ := of_decide_eq_true accepted
  exact ⟨same, alignment, ⟨_, Network.follows_sound beforeRoute⟩,
    Network.closed_cut_excludes_outlet beforeCut, ⟨_, Network.follows_sound afterRoute⟩,
    Network.closed_cut_excludes_outlet afterCut⟩

end GeoLean.RiverFormation.R03.CaptureTopology
