import GeoLean.RiverFormation.R03.ReachableVertices
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Basic

/-! Definite and possible outlet reachability for the same complete mapped edge roster. -/
namespace GeoLean.RiverFormation.R03.SnapshotEnclosure

open CaptureTopology

structure MappedEdge where
  id : String
  arrow : Arrow
  deriving DecidableEq

structure Chart where
  vertices : List String
  outlets : List String
  edges : List MappedEdge
  uniqueVertices : vertices.Nodup
  uniqueOutlets : outlets.Nodup
  uniqueEdges : (edges.map MappedEdge.id).Nodup
  registeredOutlets : ∀ outlet ∈ outlets, outlet ∈ vertices
  validEdges : ∀ edge ∈ edges, edge.arrow.origin ∈ vertices ∧ edge.arrow.destination ∈ vertices ∧
    edge.arrow.origin ∉ outlets ∧ edge.arrow.origin ≠ edge.arrow.destination

inductive EdgeState where
  | present | absent | unresolved
  deriving DecidableEq, Repr

structure Mark where
  edge : MappedEdge
  state : EdgeState

structure Snapshot (chart : Chart) where
  marks : List Mark
  roster : marks.map Mark.edge = chart.edges

/-- The input declarations must use the exact edge ids and order from the original chart. -/
def Snapshot.check (chart : Chart) (states : List (String × EdgeState)) : Option (Snapshot chart) :=
  if chart.edges.map MappedEdge.id = states.map Prod.fst then
    let marks := chart.edges.zipWith (fun edge row => Mark.mk edge row.2) states
    if roster : marks.map Mark.edge = chart.edges then some ⟨marks, roster⟩ else none
  else none

variable {chart : Chart}

def Snapshot.graph (snapshot : Snapshot chart) (enabled : Mark → Bool) : Network :=
  ⟨chart.vertices, (snapshot.marks.filter enabled).map (·.edge.arrow)⟩

private theorem Snapshot.graph_mem {snapshot : Snapshot chart} {enabled : Mark → Bool} {arrow : Arrow} :
    arrow ∈ (snapshot.graph enabled).arrows ↔
      ∃ mark ∈ snapshot.marks, enabled mark = true ∧ mark.edge.arrow = arrow := by
  simp only [Snapshot.graph, List.mem_map, List.mem_filter, and_assoc]

theorem Snapshot.graph_onRoster (snapshot : Snapshot chart) (enabled : Mark → Bool) :
    (snapshot.graph enabled).OnRoster := by
  intro arrow member
  obtain ⟨mark, marked, _, rfl⟩ := Snapshot.graph_mem.mp member
  have edge : mark.edge ∈ chart.edges := by
    rw [← snapshot.roster]
    exact List.mem_map.mpr ⟨mark, marked, rfl⟩
  exact ⟨(chart.validEdges mark.edge edge).1, (chart.validEdges mark.edge edge).2.1⟩

def Snapshot.lowerNetwork (snapshot : Snapshot chart) : Network :=
  snapshot.graph (fun mark => decide (mark.state = .present))

def Snapshot.upperNetwork (snapshot : Snapshot chart) : Network :=
  snapshot.graph (fun mark => decide (mark.state ≠ .absent))

def Snapshot.realizedNetwork (snapshot : Snapshot chart) (edgePresent : String → Bool) : Network :=
  snapshot.graph (fun mark => edgePresent mark.edge.id)

/-- Presence is by registered id, so parallel mapped edges keep their own admissibility. -/
def Snapshot.Compatible (snapshot : Snapshot chart) (edgePresent : String → Bool) : Prop :=
  ∀ mark ∈ snapshot.marks,
    (mark.state = .present → edgePresent mark.edge.id = true) ∧
    (mark.state = .absent → edgePresent mark.edge.id = false)

theorem Snapshot.encloses_edges (snapshot : Snapshot chart) {edgePresent : String → Bool}
    (compatible : snapshot.Compatible edgePresent) :
    (∀ edge ∈ snapshot.lowerNetwork.arrows, edge ∈ (snapshot.realizedNetwork edgePresent).arrows) ∧
    (∀ edge ∈ (snapshot.realizedNetwork edgePresent).arrows, edge ∈ snapshot.upperNetwork.arrows) := by
  constructor
  · intro edge member
    obtain ⟨mark, listed, present, same⟩ := Snapshot.graph_mem.mp member
    exact Snapshot.graph_mem.mpr ⟨mark, listed, (compatible mark listed).1 (of_decide_eq_true present), same⟩
  · intro edge member
    obtain ⟨mark, listed, realized, same⟩ := Snapshot.graph_mem.mp member
    refine Snapshot.graph_mem.mpr ⟨mark, listed, decide_eq_true ?_, same⟩
    intro absent
    rw [(compatible mark listed).2 absent] at realized
    contradiction

private def outletList (chart : Chart) (network : Network) (origin : String) : List String :=
  let reachable := network.reachableVertices origin
  (chart.outlets.filter (fun outlet => decide (outlet ∈ reachable))).insertionSort (· ≤ ·)

private theorem outletList_exact (chart : Chart) {network : Network} (roster : network.OnRoster)
    (origin outlet : String) : outlet ∈ outletList chart network origin ↔
      outlet ∈ chart.outlets ∧ network.Reaches origin outlet := by
  unfold outletList
  rw [List.mem_insertionSort]
  simp only [List.mem_filter, decide_eq_true_eq, network.reachableVertices_exact roster]

def Snapshot.definiteOutlets (snapshot : Snapshot chart) (origin : String) : List String :=
  outletList chart snapshot.lowerNetwork origin

def Snapshot.possibleOutlets (snapshot : Snapshot chart) (origin : String) : List String :=
  outletList chart snapshot.upperNetwork origin

def Snapshot.reachableOutlet (snapshot : Snapshot chart) (edgePresent : String → Bool)
    (origin outlet : String) : Prop := outlet ∈ chart.outlets ∧ (snapshot.realizedNetwork edgePresent).Reaches origin outlet

theorem Snapshot.encloses_outlets (snapshot : Snapshot chart) {edgePresent : String → Bool}
    (compatible : snapshot.Compatible edgePresent) (origin outlet : String) :
    (outlet ∈ snapshot.definiteOutlets origin → snapshot.reachableOutlet edgePresent origin outlet) ∧
    (snapshot.reachableOutlet edgePresent origin outlet → outlet ∈ snapshot.possibleOutlets origin) := by
  have edges := snapshot.encloses_edges compatible
  have lower := outletList_exact chart (snapshot.graph_onRoster (fun mark => decide (mark.state = .present))) origin outlet
  have upper := outletList_exact chart (snapshot.graph_onRoster (fun mark => decide (mark.state ≠ .absent))) origin outlet
  constructor
  · intro definite
    obtain ⟨registered, path⟩ := lower.mp definite
    exact ⟨registered, Network.monotone_reaches (smaller := snapshot.lowerNetwork)
      (larger := snapshot.realizedNetwork edgePresent) (fun _ found => found) edges.1 path⟩
  · rintro ⟨registered, path⟩
    exact upper.mpr ⟨registered, Network.monotone_reaches (smaller := snapshot.realizedNetwork edgePresent)
      (larger := snapshot.upperNetwork) (fun _ found => found) edges.2 path⟩

private theorem Snapshot.findMark_exact (snapshot : Snapshot chart) {mark : Mark} (member : mark ∈ snapshot.marks) :
    snapshot.marks.find? (fun row => row.edge.id == mark.edge.id) = some mark := by
  have unique : (snapshot.marks.map fun row => row.edge.id).Nodup := by
    change (snapshot.marks.map (MappedEdge.id ∘ Mark.edge)).Nodup
    rw [← List.map_map, snapshot.roster]
    exact chart.uniqueEdges
  cases found : snapshot.marks.find? (fun row => row.edge.id == mark.edge.id) with
  | none => exact False.elim ((List.find?_eq_none.mp found mark member) (by simp))
  | some selected =>
    have truth : (selected.edge.id == mark.edge.id) = true :=
      List.find?_some (p := fun (row : Mark) => row.edge.id == mark.edge.id) found
    have matching : selected.edge.id = mark.edge.id := beq_iff_eq.mp truth
    have same : selected = mark := List.inj_on_of_nodup_map unique (List.mem_of_find?_eq_some found) member matching
    rw [same]

private theorem Snapshot.realizes (snapshot : Snapshot chart) (enabled : EdgeState → Bool)
    (includePresent : enabled .present = true) (excludeAbsent : enabled .absent = false) :
    ∃ selection, snapshot.Compatible selection ∧
      snapshot.realizedNetwork selection = snapshot.graph (fun mark => enabled mark.state) := by
  let selection := fun id => ((snapshot.marks.find? (fun mark => mark.edge.id == id)).map (enabled ∘ Mark.state)).getD false
  have selected (mark : Mark) (member : mark ∈ snapshot.marks) : selection mark.edge.id = enabled mark.state := by
    simp [selection, snapshot.findMark_exact member]
  refine ⟨selection, ?_, ?_⟩
  · intro mark member
    rw [selected mark member]
    exact ⟨fun state => state ▸ includePresent, fun state => state ▸ excludeAbsent⟩
  · have filters := List.filter_congr (l := snapshot.marks) selected
    unfold Snapshot.realizedNetwork Snapshot.graph
    rw [filters]

/-- Both computed bounds are attained by compatible graphs, with unresolved ids disabled or enabled. -/
theorem Snapshot.outletBounds_exact (snapshot : Snapshot chart) (origin outlet : String) :
    (outlet ∈ snapshot.definiteOutlets origin ↔
      ∀ selection, snapshot.Compatible selection → snapshot.reachableOutlet selection origin outlet) ∧
    (outlet ∈ snapshot.possibleOutlets origin ↔
      ∃ selection, snapshot.Compatible selection ∧ snapshot.reachableOutlet selection origin outlet) := by
  constructor
  · constructor
    · exact fun lower selection compatible => (snapshot.encloses_outlets compatible origin outlet).1 lower
    · intro everywhere
      obtain ⟨selection, compatible, realized⟩ := snapshot.realizes (fun state => decide (state = .present)) rfl rfl
      have reached := everywhere selection compatible
      rw [Snapshot.reachableOutlet, realized] at reached
      exact (outletList_exact chart (snapshot.graph_onRoster _) origin outlet).mpr reached
  · constructor
    · intro upper
      obtain ⟨selection, compatible, realized⟩ := snapshot.realizes (fun state => decide (state ≠ .absent)) rfl rfl
      refine ⟨selection, compatible, ?_⟩
      rw [Snapshot.reachableOutlet, realized]
      exact (outletList_exact chart (snapshot.graph_onRoster _) origin outlet).mp upper
    · rintro ⟨selection, compatible, reached⟩
      exact (snapshot.encloses_outlets compatible origin outlet).2 reached

inductive Assessment where
  | established | contradicted | unresolved
  deriving DecidableEq, Repr

def assess (lower upper : List String) (expected : String) : Assessment :=
  if lower = [expected] ∧ upper = [expected] then .established
  else if expected ∉ upper ∨ ∃ other ∈ lower, other ≠ expected then .contradicted
  else .unresolved

def Snapshot.assessment (snapshot : Snapshot chart) (origin expected : String) : Assessment :=
  assess (snapshot.definiteOutlets origin) (snapshot.possibleOutlets origin) expected

def Snapshot.Exclusive (snapshot : Snapshot chart) (edgePresent : String → Bool) (origin expected : String) : Prop :=
  ∀ outlet, snapshot.reachableOutlet edgePresent origin outlet ↔ outlet = expected

theorem Snapshot.established_sound (snapshot : Snapshot chart) {edgePresent : String → Bool}
    (compatible : snapshot.Compatible edgePresent) {origin expected : String}
    (established : snapshot.assessment origin expected = .established) :
    snapshot.Exclusive edgePresent origin expected := by
  unfold Snapshot.assessment assess at established
  split at established
  · rename_i singleton
    intro outlet
    obtain ⟨definite, possible⟩ := snapshot.encloses_outlets compatible origin outlet
    rw [singleton.1] at definite
    rw [singleton.2] at possible
    exact ⟨fun reached => List.mem_singleton.mp (possible reached), fun selected => definite (List.mem_singleton.mpr selected)⟩
  · split at established <;> contradiction

theorem Snapshot.contradicted_sound (snapshot : Snapshot chart) {edgePresent : String → Bool}
    (compatible : snapshot.Compatible edgePresent) {origin expected : String}
    (contradicted : snapshot.assessment origin expected = .contradicted) :
    ¬ snapshot.Exclusive edgePresent origin expected := by
  unfold Snapshot.assessment assess at contradicted
  split at contradicted
  · contradiction
  · split at contradicted
    · rename_i cause
      intro exclusive
      rcases cause with absent | ⟨outlet, definite, other⟩
      · exact absent ((snapshot.encloses_outlets compatible origin expected).2 ((exclusive expected).2 rfl))
      · exact other ((exclusive outlet).1 ((snapshot.encloses_outlets compatible origin outlet).1 definite))
    · contradiction

structure Window where
  first : ℚ
  last : ℚ
  ordered : first ≤ last
  deriving DecidableEq

def Window.Contains (window : Window) (instant : ℝ) : Prop :=
  (window.first : ℝ) ≤ instant ∧ instant ≤ (window.last : ℝ)

structure Forecast (chart : Chart) where
  origin : String
  oldOutlet : String
  newOutlet : String
  issued : ℚ
  horizon : ℚ
  originRegistered : origin ∈ chart.vertices
  originNotOutlet : origin ∉ chart.outlets
  oldRegistered : oldOutlet ∈ chart.outlets
  newRegistered : newOutlet ∈ chart.outlets
  distinct : oldOutlet ≠ newOutlet
  ordered : issued < horizon

structure Observation (chart : Chart) where
  snapshot : Snapshot chart
  acquired : Window
  available : ℚ
  availableAfter : acquired.last ≤ available

structure Comparison (chart : Chart) where
  forecast : Forecast chart
  before : Observation chart
  after : Observation chart
  baselineAvailable : before.available ≤ forecast.issued
  prospectivelyIssued : forecast.issued < after.acquired.first
  withinHorizon : after.acquired.last ≤ forecast.horizon

def Comparison.check (forecast : Forecast chart) (before after : Observation chart) : Option (Comparison chart) :=
  if timed : before.available ≤ forecast.issued ∧ forecast.issued < after.acquired.first ∧
      after.acquired.last ≤ forecast.horizon then
    some ⟨forecast, before, after, timed.1, timed.2.1, timed.2.2⟩
  else none

inductive Result where
  | supported | contradicted | unresolved
  deriving DecidableEq, Repr

def Comparison.beforeAssessment (comparison : Comparison chart) : Assessment :=
  comparison.before.snapshot.assessment comparison.forecast.origin comparison.forecast.oldOutlet

def Comparison.afterAssessment (comparison : Comparison chart) : Assessment :=
  comparison.after.snapshot.assessment comparison.forecast.origin comparison.forecast.newOutlet

def Comparison.result (comparison : Comparison chart) : Result :=
  if comparison.beforeAssessment = .established ∧ comparison.afterAssessment = .established then .supported
  else if comparison.beforeAssessment = .contradicted ∨ comparison.afterAssessment = .contradicted then .contradicted
  else .unresolved

private theorem Comparison.before_le_after (comparison : Comparison chart) :
    comparison.before.acquired.last ≤ comparison.after.acquired.first :=
  comparison.before.availableAfter.trans (comparison.baselineAvailable.trans comparison.prospectivelyIssued.le)

def Comparison.outerWindow (comparison : Comparison chart) : Window :=
  ⟨comparison.before.acquired.first, comparison.after.acquired.last,
   comparison.before.acquired.ordered.trans (comparison.before_le_after.trans comparison.after.acquired.ordered)⟩

def Comparison.bracket (comparison : Comparison chart) : Option Window :=
  if comparison.result = .supported then some comparison.outerWindow else none

/-- Supported evidence fixes different endpoint outlet sets in every compatible pair of graphs. -/
theorem Comparison.supported_sound (comparison : Comparison chart)
    {beforePresent afterPresent : String → Bool}
    (beforeRealized : comparison.before.snapshot.Compatible beforePresent)
    (afterRealized : comparison.after.snapshot.Compatible afterPresent)
    (supported : comparison.result = .supported) :
    comparison.before.snapshot.Exclusive beforePresent comparison.forecast.origin comparison.forecast.oldOutlet ∧
    comparison.after.snapshot.Exclusive afterPresent comparison.forecast.origin comparison.forecast.newOutlet ∧
    comparison.forecast.oldOutlet ≠ comparison.forecast.newOutlet := by
  unfold Comparison.result at supported
  split at supported
  · rename_i established
    exact ⟨comparison.before.snapshot.established_sound beforeRealized established.1,
      comparison.after.snapshot.established_sound afterRealized established.2, comparison.forecast.distinct⟩
  · split at supported <;> contradiction

theorem Comparison.contradicted_sound (comparison : Comparison chart)
    {beforePresent afterPresent : String → Bool}
    (beforeRealized : comparison.before.snapshot.Compatible beforePresent)
    (afterRealized : comparison.after.snapshot.Compatible afterPresent)
    (contradicted : comparison.result = .contradicted) :
    ¬ (comparison.before.snapshot.Exclusive beforePresent comparison.forecast.origin comparison.forecast.oldOutlet ∧
      comparison.after.snapshot.Exclusive afterPresent comparison.forecast.origin comparison.forecast.newOutlet) := by
  unfold Comparison.result at contradicted
  split at contradicted
  · contradiction
  · split at contradicted
    · rename_i cause
      rintro ⟨beforeSwitch, afterSwitch⟩
      rcases cause with before | after
      · exact (comparison.before.snapshot.contradicted_sound beforeRealized before) beforeSwitch
      · exact (comparison.after.snapshot.contradicted_sound afterRealized after) afterSwitch
    · contradiction

/-- The outer bracket contains the interval between every admissible pair of acquisition times. -/
theorem Comparison.bracket_sound (comparison : Comparison chart) {beforeTime afterTime : ℝ}
    (supported : comparison.result = .supported)
    (before : comparison.before.acquired.Contains beforeTime) (after : comparison.after.acquired.Contains afterTime) :
    comparison.bracket = some comparison.outerWindow ∧ beforeTime ≤ afterTime ∧
      ∀ instant, beforeTime ≤ instant → instant ≤ afterTime → comparison.outerWindow.Contains instant := by
  have middle : (comparison.before.acquired.last : ℝ) ≤ (comparison.after.acquired.first : ℝ) := by
    exact_mod_cast comparison.before_le_after
  refine ⟨by simp [Comparison.bracket, supported], before.2.trans (middle.trans after.1), ?_⟩
  intro instant follows precedes
  exact ⟨before.1.trans follows, precedes.trans after.2⟩

end GeoLean.RiverFormation.R03.SnapshotEnclosure
