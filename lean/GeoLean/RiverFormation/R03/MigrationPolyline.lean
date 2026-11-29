import GeoLean.RiverFormation.R03.MigrationGate

/-! Support for an oriented survey gate on the complete selected centerline roster. -/
namespace GeoLean.RiverFormation.R03.MigrationPolyline

open MigrationGate

inductive Contact where
  | outside
  | blocked
  | crossing (fraction : ℚ)
  deriving DecidableEq, Repr

def opposite (a b : ℚ) : Prop := a < 0 ∧ 0 < b ∨ b < 0 ∧ 0 < a

instance (a b : ℚ) : Decidable (opposite a b) := by unfold opposite; infer_instance

def onGate (fraction : ℚ) : Prop := 0 ≤ fraction ∧ fraction ≤ 1

instance (fraction : ℚ) : Decidable (onGate fraction) := by unfold onGate; infer_instance

def segmentContact (gate : Gate) (a b : Point) : Contact :=
  if gate.side a = 0 ∧ gate.side b = 0 ∧
      0 ≤ max (gate.along a) (gate.along b) ∧ min (gate.along a) (gate.along b) ≤ 1 then
    .blocked
  else if opposite (gate.side a) (gate.side b) ∧ onGate (gate.segmentStation a b) then
    .crossing (gate.segmentStation a b)
  else .outside

structure Neighbors where
  previous : Option Point
  point : Point
  next : Option Point

def vertexContact (gate : Gate) (vertex : Neighbors) : Contact :=
  if gate.side vertex.point = 0 ∧ onGate (gate.along vertex.point) then
    match vertex.previous, vertex.next with
    | some a, some b =>
        if opposite (gate.side a) (gate.side b) then .crossing (gate.along vertex.point) else .blocked
    | _, _ => .blocked
  else .outside

def neighborhoods (previous : Option Point) : List Point → List Neighbors
  | [] => []
  | point :: rest => ⟨previous, point, rest.head?⟩ :: neighborhoods (some point) rest

def lineContacts (gate : Gate) (line : List Point) : List Contact :=
  ((line.zip line.tail).map fun edge => segmentContact gate edge.1 edge.2) ++
    (neighborhoods none line).map (vertexContact gate)

def allContacts (gate : Gate) (lines : List (List Point)) : List Contact := lines.flatMap (lineContacts gate)

def Contact.fraction : Contact → Option ℚ
  | .crossing fraction => some fraction
  | _ => none

def selectStation (contacts : List Contact) : Option ℚ :=
  if .blocked ∈ contacts then none
  else match contacts.filterMap Contact.fraction with
  | [] => none
  | first :: rest => if 0 < first ∧ first < 1 ∧ (∀ other ∈ rest, other = first) then some first else none

def stationFraction (gate : Gate) (lines : List (List Point)) : Option ℚ :=
  selectStation (allContacts gate lines)

/-- The endpoint event comes from a unique intersection in the interior of the surveyed segment. -/
theorem segment_crossing_sound {gate : Gate} {a b : Point} {fraction : ℚ}
    (found : segmentContact gate a b = .crossing fraction) :
    onGate fraction ∧ ∃ u : ℚ, 0 < u ∧ u < 1 ∧ gate.side (interpolate a b u) = 0 ∧
      gate.along (interpolate a b u) = fraction ∧
      (∀ v, gate.side (interpolate a b v) = 0 → v = u) := by
  unfold segmentContact at found
  split at found
  · contradiction
  · split at found
    · rename_i sides
      cases found
      have ⟨low, high, side, along, unique⟩ := gate.transverse_station a b sides.1
      exact ⟨sides.2, _, low, high, side, along, unique⟩
    · contradiction

private theorem opposite_of_intersection {a b u : ℚ} (interior : 0 < u ∧ u < 1)
    (side : (1 - u) * a + u * b = 0) (distinct : a ≠ 0 ∨ b ≠ 0) : opposite a b := by
  have weight : 0 < 1 - u := sub_pos.mpr interior.2
  rcases lt_trichotomy a 0 with negative | zero | positive
  · refine Or.inl ⟨negative, ?_⟩
    by_contra! notPositive
    linarith [mul_neg_of_pos_of_neg weight negative, mul_nonpos_of_nonneg_of_nonpos interior.1.le notPositive]
  · rw [zero, mul_zero, zero_add] at side
    exact (distinct.elim (fun h => h zero) (fun h => h ((mul_eq_zero.mp side).resolve_left interior.1.ne'))).elim
  · refine Or.inr ⟨?_, positive⟩
    by_contra! notNegative
    linarith [mul_pos weight positive, mul_nonneg interior.1.le notNegative]

/-- Every interior, noncollinear intersection on the finite gate is recorded. -/
theorem segment_crossing_complete {gate : Gate} {a b : Point} {u : ℚ}
    (interior : 0 < u ∧ u < 1) (side : gate.side (interpolate a b u) = 0)
    (noncollinear : gate.side a ≠ 0 ∨ gate.side b ≠ 0) (inside : onGate (gate.along (interpolate a b u))) :
    segmentContact gate a b = .crossing (gate.along (interpolate a b u)) := by
  have crosses : opposite (gate.side a) (gate.side b) := by
    apply opposite_of_intersection interior _ noncollinear
    rw [gate.side_affine] at side
    linear_combination side
  have facts := gate.transverse_station a b crosses
  have equal := facts.2.2.2.2 u side
  have station : gate.along (interpolate a b u) = gate.segmentStation a b := by rw [equal, facts.2.2.2.1]
  rw [station] at inside ⊢
  unfold segmentContact
  have nonzero : ¬ (gate.side a = 0 ∧ gate.side b = 0 ∧
      0 ≤ max (gate.along a) (gate.along b) ∧ min (gate.along a) (gate.along b) ≤ 1) := by
    exact fun both => noncollinear.elim (fun ha => ha both.1) (fun hb => hb both.2.1)
  rw [if_neg nonzero, if_pos ⟨crosses, inside⟩]

/-- A collinear segment meeting the closed gate is a blocker, even when another segment crosses. -/
theorem collinear_segment_blocks {gate : Gate} {a b : Point} {u : ℚ}
    (parameter : onGate u) (left : gate.side a = 0) (right : gate.side b = 0)
    (inside : onGate (gate.along (interpolate a b u))) : segmentContact gate a b = .blocked := by
  have firstNonnegative : 0 ≤ 1 - u := sub_nonneg.mpr parameter.2
  have nonneg := parameter.1
  have low : min (gate.along a) (gate.along b) ≤ gate.along (interpolate a b u) := by
    rw [gate.along_affine]
    linarith [mul_le_mul_of_nonneg_left (min_le_left (gate.along a) (gate.along b)) firstNonnegative,
      mul_le_mul_of_nonneg_left (min_le_right (gate.along a) (gate.along b)) nonneg]
  have high : gate.along (interpolate a b u) ≤ max (gate.along a) (gate.along b) := by
    rw [gate.along_affine]
    linarith [mul_le_mul_of_nonneg_left (le_max_left (gate.along a) (gate.along b)) firstNonnegative,
      mul_le_mul_of_nonneg_left (le_max_right (gate.along a) (gate.along b)) nonneg]
  unfold segmentContact
  exact if_pos ⟨left, right, inside.1.trans high, low.trans inside.2⟩

/-- A vertex contact requires transverse neighbors on both sides of the vertex. -/
theorem nontransverse_vertex_blocks {gate : Gate} {vertex : Neighbors}
    (side : gate.side vertex.point = 0) (inside : onGate (gate.along vertex.point))
    (missing : ¬ ∃ a b, vertex.previous = some a ∧ vertex.next = some b ∧ opposite (gate.side a) (gate.side b)) :
    vertexContact gate vertex = .blocked := by
  unfold vertexContact
  rw [if_pos ⟨side, inside⟩]
  cases before : vertex.previous with
  | none => rfl
  | some a =>
    cases after : vertex.next with
    | none => rfl
    | some b => exact if_neg (fun opposite => missing ⟨a, b, before, after, opposite⟩)

/-- Every consecutive segment of every original line contributes a decision. -/
theorem segment_in_roster {gate : Gate} {lines : List (List Point)} {line : List Point} {a b : Point}
    (part : line ∈ lines) (edge : (a, b) ∈ line.zip line.tail) : segmentContact gate a b ∈ allContacts gate lines := by
  exact List.mem_flatMap.mpr ⟨line, part, List.mem_append_left _ (List.mem_map_of_mem edge)⟩

/-- Every vertex contributes a decision using its actual neighbors on the same line. -/
theorem vertex_in_roster {gate : Gate} {lines : List (List Point)} {line : List Point} {vertex : Neighbors}
    (part : line ∈ lines) (item : vertex ∈ neighborhoods none line) :
    vertexContact gate vertex ∈ allContacts gate lines := by
  exact List.mem_flatMap.mpr ⟨line, part, List.mem_append_right _ (List.mem_map_of_mem item)⟩

theorem fraction_in_contacts {fraction : ℚ} {contacts : List Contact} :
    fraction ∈ contacts.filterMap Contact.fraction ↔ Contact.crossing fraction ∈ contacts := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨contact, present, selected⟩
    cases contact <;> simp [Contact.fraction] at selected
    simpa [selected] using present
  · intro present
    exact ⟨.crossing fraction, present, rfl⟩

theorem station_exact {contacts : List Contact} {fraction : ℚ} :
    selectStation contacts = some fraction ↔
      Contact.blocked ∉ contacts ∧ 0 < fraction ∧ fraction < 1 ∧
        Contact.crossing fraction ∈ contacts ∧ (∀ t, Contact.crossing t ∈ contacts → t = fraction) := by
  simp only [← fraction_in_contacts]
  unfold selectStation
  by_cases blocked : Contact.blocked ∈ contacts
  · simp [blocked]
  · simp only [blocked, if_false, not_false_eq_true, true_and]
    cases contacts.filterMap Contact.fraction with
    | nil => simp
    | cons first rest =>
      dsimp only
      by_cases admissible : 0 < first ∧ first < 1 ∧ ∀ other ∈ rest, other = first
      · rw [if_pos admissible, Option.some.injEq]
        simp only [List.mem_cons]
        constructor
        · intro same
          subst fraction
          exact ⟨admissible.1, admissible.2.1, Or.inl rfl, fun _ hit => hit.elim id (admissible.2.2 _)⟩
        · intro evidence
          exact evidence.2.2.2 first (Or.inl rfl)
      · rw [if_neg admissible]
        simp only [reduceCtorEq, false_iff]
        intro evidence
        have same := evidence.2.2.2 first List.mem_cons_self
        subst fraction
        exact admissible ⟨evidence.1, evidence.2.1,
          fun _ hit => evidence.2.2.2 _ (List.mem_cons_of_mem _ hit)⟩

/-- No eligible segment in the original roster intersects the gate at a different coordinate. -/
theorem selected_segment_coordinate {gate : Gate} {lines : List (List Point)} {line : List Point}
    {a b : Point} {fraction u : ℚ} (selected : stationFraction gate lines = some fraction)
    (part : line ∈ lines) (edge : (a, b) ∈ line.zip line.tail)
    (positive : 0 < gate.squaredLength) (interior : 0 < u ∧ u < 1) (side : gate.side (interpolate a b u) = 0)
    (noncollinear : gate.side a ≠ 0 ∨ gate.side b ≠ 0) (inside : onGate (gate.along (interpolate a b u))) :
    interpolate a b u = (gate.start.1 + fraction * gate.direction.1,
      gate.start.2 + fraction * gate.direction.2) := by
  have eligible := segment_in_roster (gate := gate) part edge
  rw [segment_crossing_complete interior side noncollinear inside] at eligible
  have same := (station_exact.mp selected).2.2.2.2 _ eligible
  simpa only [same] using gate.on_line (interpolate a b u) positive side

end GeoLean.RiverFormation.R03.MigrationPolyline
