import GeoLean.Coupling.WaterCarbonFeedbackContinuation

/-! Chain the interior comparison across the exact joined path of a completed
transport and recover its original terminal state and certified error. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackRunContinuation

open GeoLean.Coupling.WaterCarbonFeedbackComparison (component scale segmentReference)
open GeoLean.Coupling.WaterCarbonFeedbackContinuation
  (StrictInside EquationInBox SegmentEnclosure onSegment interiorTube_encloses segmentReference_zero
    segmentReference_finish shared_knot_error)
open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Point RealPoint Segment Linked Registered Role)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked)
open GeoLean.Coupling.WaterCarbonFeedbackTransport (Stage Transport Sound transport transport_sound duration)
open GeoLean.Validation.SharedSystematicConsistency (Band)
open Set

noncomputable section

structure PathSpec (path : List Segment) (horizon : Band) (opening terminal : Point) : Prop where
  linked : Linked path
  ordered : ∀ row ∈ path, row.interval.1 < row.interval.2
  first : (path.head?.map fun row => (row.interval.1, row.left)) = some (horizon.1, opening)
  last : (path.getLast?.map fun row => (row.interval.2, row.right)) = some (horizon.2, terminal)

private theorem linked_covers {first : Segment} {rest : List Segment} {finish : ℚ}
    (linked : Linked (first :: rest))
    (ordered : ∀ row ∈ first :: rest, row.interval.1 < row.interval.2)
    (terminal : (first :: rest).getLast?.map (fun row => row.interval.2) = some finish) (time : ℝ) :
    time ∈ Icc (first.interval.1 : ℝ) (finish : ℝ) ↔
      ∃ row ∈ first :: rest, time ∈ Icc (row.interval.1 : ℝ) (row.interval.2 : ℝ) := by
  induction rest generalizing first time with
  | nil =>
    have same := Option.some.inj (show some first.interval.2 = some finish from terminal)
    subst finish
    simp
  | cons next rest ih =>
    obtain ⟨knot, _, linkedTail⟩ := linked
    have tail := ih (first := next) linkedTail (fun row hm => ordered row (List.mem_cons_of_mem _ hm))
      (by simpa only [List.getLast?_cons_cons] using terminal)
    have startsBeforeKnot : (first.interval.1 : ℝ) ≤ (next.interval.1 : ℝ) := by
      rw [← knot]
      exact Rat.cast_le.mpr (ordered first List.mem_cons_self).le
    have knotBeforeFinish : (next.interval.1 : ℝ) ≤ (finish : ℝ) := by
      have nextWithin : (next.interval.1 : ℝ) ∈ Icc (next.interval.1 : ℝ) (next.interval.2 : ℝ) :=
        ⟨le_rfl, Rat.cast_le.mpr (ordered next (List.mem_cons_of_mem _ List.mem_cons_self)).le⟩
      exact ((tail (next.interval.1 : ℝ)).mpr ⟨next, List.mem_cons_self, nextWithin⟩).2
    constructor
    · intro ht
      by_cases before : time ≤ (next.interval.1 : ℝ)
      · exact ⟨first, List.mem_cons_self, ht.1, by simpa only [knot] using before⟩
      · obtain ⟨row, member, inRow⟩ := (tail time).mp ⟨(lt_of_not_ge before).le, ht.2⟩
        exact ⟨row, List.mem_cons_of_mem _ member, inRow⟩
    · rintro ⟨row, member, atRow⟩
      rcases List.mem_cons.mp member with rfl | later
      · exact ⟨atRow.1, (by simpa only [knot] using atRow.2 : time ≤ (next.interval.1 : ℝ)).trans knotBeforeFinish⟩
      · have ht := (tail time).mpr ⟨row, later, atRow⟩
        exact ⟨startsBeforeKnot.trans ht.1, ht.2⟩

theorem PathSpec.covers {path : List Segment} {horizon : Band} {opening terminal : Point}
    (selected : PathSpec path horizon opening terminal) (time : ℝ) :
    time ∈ Icc (horizon.1 : ℝ) (horizon.2 : ℝ) ↔
      ∃ row ∈ path, time ∈ Icc (row.interval.1 : ℝ) (row.interval.2 : ℝ) := by
  cases path with
  | nil =>
    have h := selected.first
    simp at h
  | cons first rest =>
    have head := Option.some.inj (show some (first.interval.1, first.left) = some (horizon.1, opening) from selected.first)
    have start : first.interval.1 = horizon.1 := congrArg (fun pair : ℚ × Point => pair.1) head
    have last := congrArg (Option.map Prod.fst) selected.last
    have h := linked_covers selected.linked selected.ordered
      (by simpa only [Option.map_map, Function.comp_def, Option.map_some] using last) time
    simpa only [start] using h

def EquationOnHorizon (model : Model) (path : ℝ → RealPoint) (horizon : Band) : Prop :=
  ContinuousOn path (Icc (horizon.1 : ℝ) (horizon.2 : ℝ)) ∧
    ∀ t ∈ Ico (horizon.1 : ℝ) (horizon.2 : ℝ),
      model.inDomain (path t) → HasDerivWithinAt path (model.rhsReal (path t)) (Ioi t) t

private theorem segment_equation {model : Model} {path : ℝ → RealPoint} {horizon : Band}
    {rows : List Segment} {opening terminal : Point} (spec : PathSpec rows horizon opening terminal)
    (equation : EquationOnHorizon model path horizon) {row : Segment} (member : row ∈ rows) :
    EquationInBox model (onSegment path row) (duration row : ℝ) := by
  let start : ℝ := row.interval.1
  have translated (t : ℝ) (inside : t ∈ Icc 0 (duration row : ℝ)) :
      t + start ∈ Icc (horizon.1 : ℝ) (horizon.2 : ℝ) := by
    apply (spec.covers _).mpr
    have finish := inside.2
    rw [duration, Rat.cast_sub] at finish
    exact ⟨row, member, by dsimp [start]; linarith only [inside.1], by dsimp [start]; linarith only [finish]⟩
  refine ⟨equation.1.comp (continuous_id.add continuous_const).continuousOn translated, ?_⟩
  intro t inside inBox
  have latest : (row.interval.2 : ℝ) ∈ Icc (horizon.1 : ℝ) (horizon.2 : ℝ) :=
    (spec.covers _).mpr ⟨row, member, Rat.cast_le.mpr (spec.ordered row member).le, le_rfl⟩
  have beforeEnd : t + start < (row.interval.2 : ℝ) := by
    have limit := inside.2
    rw [duration, Rat.cast_sub] at limit
    dsimp [start]
    linarith only [limit]
  have localDeriv := equation.2 (t + start)
    ⟨(translated t ⟨inside.1.le, inside.2.le⟩).1, beforeEnd.trans_le latest.2⟩ inBox
  have linear : HasDerivAt (fun u : ℝ => u + start) 1 t := by
    simpa only [id_eq] using (hasDerivAt_id t).add_const start
  have mapped : MapsTo (fun u : ℝ => u + start) (Ioi t) (Ioi (t + start)) :=
    fun _ h => add_lt_add_right h start
  simpa only [onSegment, Function.comp_def, one_smul] using localDeriv.scomp t linear.hasDerivWithinAt mapped

private def OpeningWithin (model : Model) (path : ℝ → RealPoint) (incoming : ℚ) : List Segment → Prop
  | [] => True
  | first :: _ => ∀ i, |component i (onSegment path first 0 - segmentReference first 0)| ≤ scale model i * (incoming : ℝ)

def EnclosedPath (model : Model) (path : ℝ → RealPoint) (rows : List Segment) (stages : List Stage) : Prop :=
  List.Forall₂ (fun row stage => stage.segment = row ∧
    SegmentEnclosure model row stage.enclosure (onSegment path row)) rows stages

private theorem complete_path {model : Model} (stability : Checked model) (path : ℝ → RealPoint)
    {rows : List Segment} {incoming : ℚ} {result : Transport} (traced : Sound model rows incoming result)
    (linked : Linked rows) (equations : ∀ row ∈ rows, EquationInBox model (onSegment path row) (duration row : ℝ))
    (opening : OpeningWithin model path incoming rows) (complete : result.stop = .complete) :
    EnclosedPath model path rows result.stages := by
  induction traced with
  | complete => exact .nil
  | defects => contradiction
  | growth => contradiction
  | domain => contradiction
  | @onward row rest incoming bound later defects _ rounded _ interior tail ih =>
    have here := interiorTube_encloses stability defects rounded interior (onSegment path row)
      (equations row List.mem_cons_self) opening
    have nextOpening : OpeningWithin model path bound.endpoint rest := by
      cases rest with
      | nil => trivial
      | cons next later =>
        obtain ⟨clock, sample, _⟩ := linked
        intro i
        exact shared_knot_error (sub_pos.mpr defects.ordered) clock sample here i
    have nextLinked : Linked rest := by
      cases rest with
      | nil => trivial
      | cons next later => exact linked.2.2
    exact .cons ⟨rfl, here⟩ (ih nextLinked (fun row member => equations row (List.mem_cons_of_mem _ member)) nextOpening complete)

theorem EnclosedPath.for_segment {model : Model} {path : ℝ → RealPoint}
    {rows : List Segment} {stages : List Stage} (enclosed : EnclosedPath model path rows stages)
    {row : Segment} (member : row ∈ rows) : ∃ stage ∈ stages, stage.segment = row ∧
      SegmentEnclosure model row stage.enclosure (onSegment path row) := by
  induction enclosed with
  | nil => simp at member
  | @cons first stage rest later atFirst _ ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst row
      exact ⟨stage, List.mem_cons_self, atFirst⟩
    · obtain ⟨retained, present, enclosure⟩ := ih tail
      exact ⟨retained, List.mem_cons_of_mem _ present, enclosure⟩

theorem EnclosedPath.for_stage {model : Model} {path : ℝ → RealPoint}
    {rows : List Segment} {stages : List Stage} (enclosed : EnclosedPath model path rows stages)
    {stage : Stage} (member : stage ∈ stages) : SegmentEnclosure model stage.segment stage.enclosure (onSegment path stage.segment) := by
  induction enclosed with
  | nil => simp at member
  | @cons row first rest later atFirst _ ih =>
    rcases List.mem_cons.mp member with same | tail
    · subst stage
      rw [atFirst.1]
      exact atFirst.2
    · exact ih tail

structure HorizonEnclosure (model : Model) (path : ℝ → RealPoint) (rows : List Segment)
    (result : Transport) (horizon : Band) (terminal : Point) : Prop where
  eachStage : EnclosedPath model path rows result.stages
  interior : ∀ t ∈ Icc (horizon.1 : ℝ) (horizon.2 : ℝ), StrictInside model (path t)
  terminalError : ∃ radius, result.finalRadius = some radius ∧
    ∀ i, |component i (path (horizon.2 : ℝ) - Point.real terminal)| ≤ scale model i * (radius : ℝ)

theorem enclose_horizon {model : Model} (stability : Checked model) (path : ℝ → RealPoint)
    {rows : List Segment} {result : Transport} {horizon : Band} {opening terminal : Point}
    (spec : PathSpec rows horizon opening terminal) (traced : Sound model rows 0 result)
    (complete : result.stop = .complete) (equation : EquationOnHorizon model path horizon)
    (initial : path (horizon.1 : ℝ) = Point.real opening) : HorizonEnclosure model path rows result horizon terminal := by
  have start : OpeningWithin model path 0 rows := by
    cases rows with
    | nil => trivial
    | cons first rest =>
      have same := Option.some.inj (show some (first.interval.1, first.left) = some (horizon.1, opening) from spec.first)
      have clock : first.interval.1 = horizon.1 := congrArg (fun pair : ℚ × Point => pair.1) same
      have sample : first.left = opening := congrArg (fun pair : ℚ × Point => pair.2) same
      intro i
      rw [onSegment, zero_add, segmentReference_zero, clock, sample, initial]
      cases i <;> simp [component]
  have enclosed := complete_path stability path traced spec.linked (fun row h => segment_equation spec equation h) start complete
  refine ⟨enclosed, ?_, ?_⟩
  · intro time inTime
    obtain ⟨row, member, within⟩ := (spec.covers time).mp inTime
    obtain ⟨stage, _, _, bounds⟩ := enclosed.for_segment member
    let elapsed := time - (row.interval.1 : ℝ)
    have inside : elapsed ∈ Icc 0 (duration row : ℝ) := by
      exact ⟨sub_nonneg.mpr within.1, by simpa only [elapsed, duration, Rat.cast_sub] using sub_le_sub_right within.2 (row.interval.1 : ℝ)⟩
    simpa only [onSegment, elapsed, sub_add_cancel] using bounds.1 elapsed inside
  · have aligned := (traced.complete_covers complete).1
    have finish := spec.last
    rw [← aligned, List.getLast?_map, Option.map_map] at finish
    cases last : result.stages.getLast? with
    | none => simp [last] at finish
    | some stage =>
      have same : (stage.segment.interval.2, stage.segment.right) = (horizon.2, terminal) := by
        exact Option.some.inj (by simpa only [last, Option.map_some, Function.comp_def] using finish)
      have clock : stage.segment.interval.2 = horizon.2 := congrArg (fun pair : ℚ × Point => pair.1) same
      have sample : stage.segment.right = terminal := congrArg (fun pair : ℚ × Point => pair.2) same
      have member := List.mem_of_getLast? last
      have segmentMember : stage.segment ∈ rows := aligned ▸ (List.mem_map.mpr ⟨stage, member, rfl⟩)
      have durationPositive : 0 < duration stage.segment := sub_pos.mpr (spec.ordered _ segmentMember)
      have bounds := enclosed.for_stage member
      refine ⟨stage.enclosure.endpoint, ?_, ?_⟩
      · simp [Transport.finalRadius, guard, complete, last]
      · intro i
        have endState := bounds.2.2 i
        change |component i (onSegment path stage.segment (duration stage.segment : ℝ) -
          segmentReference stage.segment (duration stage.segment : ℝ))| ≤ _ at endState
        rw [segmentReference_finish stage.segment durationPositive] at endState
        simpa only [onSegment, duration, Rat.cast_sub, sub_add_cancel, clock, sample] using endState

theorem registered_enclosed {water carbon original} (registered : Registered water carbon original)
    (stability : Checked registered.model) (role : Role) (path : ℝ → RealPoint)
    (complete : (transport registered role).stop = .complete)
    (equation : EquationOnHorizon registered.model path (registered.run role).horizon)
    (initial : path ((registered.run role).horizon.1 : ℝ) = Point.real (registered.run role).opening) :
    HorizonEnclosure registered.model path (registered.paths role) (transport registered role)
      (registered.run role).horizon (registered.run role).terminal := by
  obtain ⟨linked, ordered, first, last⟩ := registered.path_covers role
  exact enclose_horizon stability path ⟨linked, ordered, first, last⟩
    (transport_sound registered stability role) complete equation initial

end
end GeoLean.Coupling.WaterCarbonFeedbackRunContinuation
