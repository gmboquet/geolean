import GeoLean.RiverFormation.R03.CaptureTopology

/-! Compute the entire finite reachable set, including graphs with cycles. -/
namespace GeoLean.RiverFormation.R03.CaptureTopology

open GeoLean.Wire.Graph (VertexPath vertexPath_append vertexPath_simple_bound)

def Network.OnRoster (network : Network) : Prop :=
  ∀ arrow ∈ network.arrows, arrow.origin ∈ network.vertices ∧ arrow.destination ∈ network.vertices

theorem Network.monotone_reaches {smaller larger : Network}
    (vertices : ∀ vertex ∈ smaller.vertices, vertex ∈ larger.vertices)
    (edges : ∀ arrow ∈ smaller.arrows, arrow ∈ larger.arrows)
    {origin destination : String} (reaches : smaller.Reaches origin destination) :
    larger.Reaches origin destination := by
  obtain ⟨steps, path⟩ := reaches
  refine ⟨steps, ?_⟩
  induction path with
  | done present => exact .done (vertices _ present)
  | step first _ ih => exact .step (edges _ first) ih

private def Network.advance (network : Network) (known : List String) : List String :=
  let arrived := (network.arrows.filter (fun arrow => decide (arrow.origin ∈ known))).map Arrow.destination
  network.vertices.filter (fun vertex => decide (vertex ∈ known ∨ vertex ∈ arrived))

private theorem Network.mem_advance {network : Network} {known : List String} {destination : String} :
    destination ∈ network.advance known ↔ destination ∈ network.vertices ∧
      (destination ∈ known ∨ ∃ origin ∈ known, network.edge origin destination) := by
  simp only [Network.advance, List.mem_filter, decide_eq_true_eq, List.mem_map]
  constructor
  · rintro ⟨registered, member | ⟨arrow, ⟨inArrows, present⟩, rfl⟩⟩
    · exact ⟨registered, Or.inl member⟩
    · exact ⟨registered, Or.inr ⟨arrow.origin, present, by cases arrow; exact inArrows⟩⟩
  · rintro ⟨registered, member | ⟨origin, present, edge⟩⟩
    · exact ⟨registered, Or.inl member⟩
    · exact ⟨registered, Or.inr ⟨⟨origin, destination⟩, ⟨edge, present⟩, rfl⟩⟩

private def Network.expand (network : Network) : Nat → List String → List String
  | 0, known => known
  | fuel + 1, known => network.expand fuel (network.advance known)

private def Network.expandUntilStable (network : Network) : Nat → List String → List String
  | 0, known => known
  | fuel + 1, known =>
    let next := network.advance known
    if next = known then known else network.expandUntilStable fuel next

private theorem Network.expand_fixed (network : Network) {known : List String}
    (fixed : network.advance known = known) (fuel : Nat) : network.expand fuel known = known := by
  induction fuel with
  | zero => rfl
  | succ _ ih => simp only [Network.expand, fixed, ih]

private theorem Network.expandUntilStable_eq (network : Network) (fuel : Nat) (known : List String) :
    network.expandUntilStable fuel known = network.expand fuel known := by
  induction fuel generalizing known with
  | zero => rfl
  | succ fuel ih =>
    simp only [Network.expandUntilStable, Network.expand]
    split
    · rename_i stable
      rw [stable, network.expand_fixed stable fuel]
    · exact ih _

private theorem Network.expand_sound {network : Network} {source : String} (fuel : Nat) (known : List String)
    (reached : ∀ vertex ∈ known, network.Reaches source vertex) {destination : String}
    (mem : destination ∈ network.expand fuel known) : network.Reaches source destination := by
  induction fuel generalizing known with
  | zero => exact reached destination mem
  | succ fuel ih =>
    apply ih (network.advance known) _ mem
    intro vertex member
    obtain ⟨live, prior | ⟨origin, prior, edge⟩⟩ := Network.mem_advance.mp member
    · exact reached vertex prior
    · obtain ⟨steps, path⟩ := reached origin prior
      exact ⟨steps ++ [vertex], vertexPath_append path (.step edge (.done live))⟩

private theorem Network.expand_preserves {network : Network} {vertex : String}
    (fuel : Nat) (known : List String) (registered : vertex ∈ network.vertices) (member : vertex ∈ known) :
    vertex ∈ network.expand fuel known := by
  induction fuel generalizing known with
  | zero => exact member
  | succ _ ih => exact ih _ (Network.mem_advance.mpr ⟨registered, Or.inl member⟩)

private theorem Network.expand_contains_path {network : Network} (roster : network.OnRoster)
    {origin destination : String} {steps : List String}
    (path : VertexPath network.edge (· ∈ network.vertices) origin steps destination)
    (fuel : Nat) (known : List String) (starts : origin ∈ known) (enough : steps.length ≤ fuel) :
    destination ∈ network.expand fuel known := by
  induction path generalizing fuel known with
  | done registered => exact Network.expand_preserves fuel known registered starts
  | @step origin next target rest first _ ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have arrived : next ∈ network.advance known :=
        Network.mem_advance.mpr ⟨(roster ⟨origin, next⟩ first).2, Or.inr ⟨origin, starts, first⟩⟩
      exact ih fuel (network.advance known) arrived (Nat.le_of_succ_le_succ enough)

/-- Breadth expansion is bounded by the size of the vertex inventory. -/
def Network.reachableVertices (network : Network) (source : String) : List String :=
  network.expandUntilStable network.vertices.length (if source ∈ network.vertices then [source] else [])

theorem Network.reachableVertices_exact {network : Network} (roster : network.OnRoster) (source destination : String) :
    destination ∈ network.reachableVertices source ↔ network.Reaches source destination := by
  rw [Network.reachableVertices, Network.expandUntilStable_eq]
  constructor
  · apply Network.expand_sound
    intro vertex member
    by_cases registered : source ∈ network.vertices
    · have same : vertex = source := by simpa [registered] using member
      subst vertex
      exact ⟨[], .done registered⟩
    · simp [registered] at member
  · rintro ⟨steps, path⟩
    have sources : ∀ a b, network.edge a b → a ∈ network.vertices :=
      fun a b edge => (roster ⟨a, b⟩ edge).1
    obtain ⟨shorter, simple, bound⟩ := vertexPath_simple_bound sources network.vertices (fun _ present => present) path
    have registered := GeoLean.Wire.Graph.vertexPath_source_live sources simple
    rw [if_pos registered]
    exact Network.expand_contains_path roster simple _ _ (by simp) (Nat.le_trans (Nat.le_succ _) bound)

end GeoLean.RiverFormation.R03.CaptureTopology
