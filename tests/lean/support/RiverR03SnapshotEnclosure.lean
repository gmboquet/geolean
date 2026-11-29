import GeoLean.RiverFormation.R03.SnapshotEnclosure

open GeoLean.RiverFormation.R03.CaptureTopology
open GeoLean.RiverFormation.R03.SnapshotEnclosure

/-! Controlled R03 observations on SciCert's five-node route-change scenario. -/

private def chart : Chart where
  vertices := ["headwater", "old-channel", "new-channel", "old-outlet", "new-outlet"]
  outlets := ["old-outlet", "new-outlet"]
  edges := [⟨"old-entry", "headwater", "old-channel"⟩, ⟨"old-exit", "old-channel", "old-outlet"⟩,
    ⟨"new-entry", "headwater", "new-channel"⟩, ⟨"new-exit", "new-channel", "new-outlet"⟩]
  uniqueVertices := by decide +kernel
  uniqueOutlets := by decide +kernel
  uniqueEdges := by decide +kernel
  registeredOutlets := by decide +kernel
  validEdges := by decide +kernel

private def edges (oldEntry newEntry : EdgeState) : List (String × EdgeState) :=
  [("old-entry", oldEntry), ("old-exit", .present), ("new-entry", newEntry), ("new-exit", .present)]

private def baseline : Option (Observation chart) := do
  let snapshot ← Snapshot.check chart (edges .present .absent)
  return ⟨snapshot, ⟨1 / 2, 1, by decide +kernel⟩, 3 / 2, by decide +kernel⟩

private def followUp (states : List (String × EdgeState)) : Option (Observation chart) := do
  let snapshot ← Snapshot.check chart states
  return ⟨snapshot, ⟨5, 11 / 2, by decide +kernel⟩, 8, by decide +kernel⟩

private def forecast (issue : ℚ) (ordered : issue < 6) : Forecast chart where
  origin := "headwater"
  oldOutlet := "old-outlet"
  newOutlet := "new-outlet"
  issued := issue
  horizon := 6
  originRegistered := by decide +kernel
  originNotOutlet := by decide +kernel
  oldRegistered := by decide +kernel
  newRegistered := by decide +kernel
  distinct := by decide +kernel
  ordered := ordered

private def compareAt (issue : ℚ) (ordered : issue < 6) (states : List (String × EdgeState)) :
    Option (Comparison chart) := do
  let before ← baseline
  let after ← followUp states
  Comparison.check (forecast issue ordered) before after

private structure Reading where
  beforeDefinite : List String
  beforePossible : List String
  afterDefinite : List String
  afterPossible : List String
  result : Result
  bracket : Option Window
  deriving DecidableEq

private def observe (oldEntry newEntry : EdgeState) : Option Reading := do
  let compared ← compareAt 2 (by decide) (edges oldEntry newEntry)
  let origin := compared.forecast.origin
  return ⟨compared.before.snapshot.definiteOutlets origin, compared.before.snapshot.possibleOutlets origin,
    compared.after.snapshot.definiteOutlets origin, compared.after.snapshot.possibleOutlets origin,
    compared.result, compared.bracket⟩

theorem riverR03_supports_only_the_observation_bracket : observe .absent .present =
    some ⟨["old-outlet"], ["old-outlet"], ["new-outlet"], ["new-outlet"],
      .supported, some ⟨1 / 2, 11 / 2, by decide +kernel⟩⟩ := by
  decide +kernel

theorem riverR03_preserves_possible_competing_outlet : observe .unresolved .present =
    some ⟨["old-outlet"], ["old-outlet"], ["new-outlet"], ["new-outlet", "old-outlet"], .unresolved, none⟩ := by
  decide +kernel

theorem riverR03_equivocal_or_absent_expected_paths :
    observe .present .present =
      some ⟨["old-outlet"], ["old-outlet"], ["new-outlet", "old-outlet"], ["new-outlet", "old-outlet"], .contradicted, none⟩ ∧
    observe .present .absent =
      some ⟨["old-outlet"], ["old-outlet"], ["old-outlet"], ["old-outlet"], .contradicted, none⟩ := by
  decide +kernel

theorem riverR03_refuses_missing_or_reordered_edge :
    (followUp (edges .absent .present).tail).isNone = true ∧
    (followUp (edges .absent .present).reverse).isNone = true := by
  decide +kernel

theorem riverR03_refuses_issue_at_follow_up :
    (compareAt 5 (by decide) (edges .absent .present)).isNone = true := by
  decide +kernel

private def cyclic : Network :=
  ⟨["start", "loop", "outlet", "isolated"], [⟨"start", "loop"⟩, ⟨"loop", "start"⟩, ⟨"loop", "outlet"⟩]⟩

theorem riverR03_cyclic_reach_stays_on_roster : cyclic.reachableVertices "start" = ["start", "loop", "outlet"] := by
  decide +kernel

#print axioms Network.reachableVertices_exact
#print axioms Snapshot.encloses_edges
#print axioms Snapshot.encloses_outlets
#print axioms Snapshot.outletBounds_exact
#print axioms Snapshot.established_sound
#print axioms Snapshot.contradicted_sound
#print axioms Comparison.supported_sound
#print axioms Comparison.contradicted_sound
#print axioms Comparison.bracket_sound
#print axioms riverR03_supports_only_the_observation_bracket
#print axioms riverR03_preserves_possible_competing_outlet
#print axioms riverR03_equivocal_or_absent_expected_paths
#print axioms riverR03_refuses_missing_or_reordered_edge
#print axioms riverR03_refuses_issue_at_follow_up
#print axioms riverR03_cyclic_reach_stays_on_roster
