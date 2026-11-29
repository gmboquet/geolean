import GeoLean.Dynamics.AffineForcingWindow
import GeoLean.Dynamics.ScientificChainAffineSchedule

/-! Real forcing containment for the exact same rational bands and clipped
microsegments returned by the original affine schedule replay. -/
namespace GeoLean.Dynamics.AffineForcingWindow

open GeoLean.Dynamics.ForcedMultirateHistory (AffineSegment TraceStep RealPoint checkChain checkStage_conditions FollowsStage)

def Interval.containsReal (box : Interval) (value : ℝ) : Prop :=
  (box.lower : ℝ) ≤ value ∧ value ≤ (box.upper : ℝ)

theorem Interval.containsReal_cast {box : Interval} {value : ℚ} :
    box.containsReal (value : ℝ) ↔ box.contains value := by
  simp only [Interval.containsReal, Interval.contains, Rat.cast_le]

theorem Interval.affine_contains_real {box : Interval} {value : ℝ} {scale offset : ℚ}
    (bound : box.containsReal value) : (box.affine scale offset).containsReal ((scale : ℝ) * value + offset) := by
  simp only [Interval.affine, Interval.containsReal, Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_mul]
  by_cases sign : 0 ≤ (scale : ℝ)
  · exact ⟨(min_le_left _ _).trans (add_le_add_right (mul_le_mul_of_nonneg_left bound.1 sign) _),
      (add_le_add_right (mul_le_mul_of_nonneg_left bound.2 sign) _).trans (le_max_right _ _)⟩
  · have nonpositive : (scale : ℝ) ≤ 0 := le_of_lt (lt_of_not_ge sign)
    exact ⟨(min_le_right _ _).trans (add_le_add_right (mul_le_mul_of_nonpos_left bound.2 nonpositive) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left bound.1 nonpositive) _).trans (le_max_left _ _)⟩

theorem Interval.expand_contains_real {box : Interval} {nominal actual : ℝ} {radius : ℚ}
    (base : box.containsReal nominal) (error : |actual - nominal| ≤ (radius : ℝ)) :
    (box.expand radius).containsReal actual := by
  obtain ⟨lower, upper⟩ := base
  obtain ⟨down, up⟩ := abs_le.mp error
  simp only [Interval.containsReal, Interval.expand, Rat.cast_sub, Rat.cast_add]
  constructor <;> linarith

theorem Interval.affine_expand_contains_real {box : Interval} {nominal actual : ℝ} {radius scale offset : ℚ}
    (base : box.containsReal nominal) (error : |actual - nominal| ≤ (radius : ℝ)) :
    ((box.affine scale offset).expand (|scale| * radius)).containsReal ((scale : ℝ) * actual + offset) := by
  apply expand_contains_real (affine_contains_real base)
  rw [show (scale : ℝ) * actual + offset - ((scale : ℝ) * nominal + offset) =
    (scale : ℝ) * (actual - nominal) by ring, abs_mul, Rat.cast_mul, Rat.cast_abs]
  exact mul_le_mul_of_nonneg_left error (abs_nonneg _)

theorem Interval.intersection_contains_real {first second : Interval} {value : ℝ}
    (insideFirst : first.containsReal value) (insideSecond : second.containsReal value) :
    (first.intersection second).containsReal value := by
  simpa only [Interval.intersection, Interval.containsReal, Rat.cast_max, Rat.cast_min] using
    And.intro (max_le insideFirst.1 insideSecond.1) (le_min insideFirst.2 insideSecond.2)

noncomputable def Segment.valueReal (segment : Segment) (time : ℝ) : ℝ :=
  (segment.slope : ℝ) * time + segment.intercept

/-- The rational endpoint tests for a clipped affine piece also bound every
    intermediate real time, including degenerate intersections. -/
theorem Stage.nominalOn_contains_real {stage : Stage} {piece : Segment} {clip enclosing : Interval} {time : ℝ}
    (projected : stage.nominalOn? clip = some enclosing) (fromStage : piece ∈ stage.segments)
    (inSegment : piece.time.containsReal time) (inClip : clip.containsReal time) :
    enclosing.containsReal (piece.valueReal time) := by
  let overlap := piece.time.intersection clip
  have inOverlap : overlap.containsReal time := Interval.intersection_contains_real inSegment inClip
  have ordered : overlap.lower ≤ overlap.upper := by exact_mod_cast inOverlap.1.trans inOverlap.2
  have left := Stage.nominalOn_contains projected fromStage
    (show piece.time.contains overlap.lower from ⟨le_max_left _ _, ordered.trans (min_le_left _ _)⟩)
    (show clip.contains overlap.lower from ⟨le_max_right _ _, ordered.trans (min_le_right _ _)⟩)
  have right := Stage.nominalOn_contains projected fromStage
    (show piece.time.contains overlap.upper from ⟨(le_max_left _ _).trans ordered, min_le_left _ _⟩)
    (show clip.contains overlap.upper from ⟨(le_max_right _ _).trans ordered, min_le_right _ _⟩)
  have extremes : enclosing.lower ≤ (overlap.affine piece.slope piece.intercept).lower ∧
      (overlap.affine piece.slope piece.intercept).upper ≤ enclosing.upper :=
    ⟨le_min left.1 right.1, max_le left.2 right.2⟩
  have bounded := Interval.affine_contains_real (scale := piece.slope) (offset := piece.intercept) inOverlap
  exact ⟨(by exact_mod_cast extremes.1 : (enclosing.lower : ℝ) ≤ (overlap.affine piece.slope piece.intercept).lower).trans
      bounded.1,
    bounded.2.trans (by exact_mod_cast extremes.2)⟩

theorem Stage.enclose_contains_real {stage : Stage} {stageIndex : Nat} {clip : Interval} {scale offset : ℚ}
    {row : StageEnclosure} {piece : Segment} {time actual : ℝ}
    (replayed : stage.enclose? stageIndex clip scale offset = some row)
    (fromStage : piece ∈ stage.segments) (inSegment : piece.time.containsReal time) (inClip : clip.containsReal time)
    (stateError : |actual - piece.valueReal time| ≤ (stage.stateErrorUpper : ℝ)) :
    row.forcingEnclosure.containsReal ((scale : ℝ) * actual + offset) := by
  unfold Stage.enclose? at replayed
  obtain ⟨_, admitted, projected⟩ := Option.bind_eq_some_iff.mp replayed
  cases Option.some.inj projected
  exact Interval.affine_expand_contains_real
    (stage.nominalOn_contains_real admitted fromStage inSegment inClip) stateError

theorem encloseWindow_contains_stage_real {stages : List Stage} {requested : Interval} {center scale offset : ℚ}
    {window : Window} {row : StageEnclosure} {value : ℝ}
    (replayed : encloseWindow? stages requested center scale offset = some window)
    (inWindow : row ∈ window.stageEnclosures) (inRow : row.forcingEnclosure.containsReal value) :
    window.forcingEnclosure.containsReal value := by
  have ordered : row.forcingEnclosure.lower ≤ row.forcingEnclosure.upper := by exact_mod_cast inRow.1.trans inRow.2
  have left := encloseWindow_contains_stage replayed inWindow ⟨le_rfl, ordered⟩
  have right := encloseWindow_contains_stage replayed inWindow ⟨ordered, le_rfl⟩
  exact ⟨(by exact_mod_cast left.1 : (window.forcingEnclosure.lower : ℝ) ≤ row.forcingEnclosure.lower).trans inRow.1,
    inRow.2.trans (by exact_mod_cast right.2)⟩

theorem encloseWindow_contains_actual_real {stages : List Stage} {requested stageClip : Interval} {center scale offset : ℚ}
    {window : Window} {row : StageEnclosure} {stage : Stage} {stageIndex : Nat} {piece : Segment} {time actual : ℝ}
    (replayed : encloseWindow? stages requested center scale offset = some window)
    (inWindow : row ∈ window.stageEnclosures)
    (stageReplayed : stage.enclose? stageIndex stageClip scale offset = some row)
    (fromStage : piece ∈ stage.segments) (inSegment : piece.time.containsReal time) (inClip : stageClip.containsReal time)
    (stateError : |actual - piece.valueReal time| ≤ (stage.stateErrorUpper : ℝ)) :
    window.forcingEnclosure.containsReal ((scale : ℝ) * actual + offset) :=
  encloseWindow_contains_stage_real replayed inWindow
    (Stage.enclose_contains_real stageReplayed fromStage inSegment inClip stateError)

def traceWindowStage (step : TraceStep) : Stage :=
  ⟨⟨step.stage.start, step.stage.finish⟩, step.stage.fastPoints, step.next.totalError⟩

private theorem checkedTrace_ratio {m degree slowForcing initial stages trace}
    (checked : checkChain m degree slowForcing initial stages = some trace) {step : TraceStep}
    (member : step ∈ trace) : step.stage.fastPoints.length = step.stage.ratio + 1 := by
  induction stages generalizing initial trace with
  | nil => cases Option.some.inj checked; simp at member
  | cons entry rest ih =>
    obtain ⟨next, accepted, tail⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨traceTail, checkedTail, packed⟩ := Option.bind_eq_some_iff.mp tail
    cases Option.some.inj packed
    rcases List.mem_cons.mp member with first | later
    · subst step
      obtain ⟨_, _, conditions, _⟩ := checkStage_conditions accepted
      exact conditions.1.2.2.2.2.1
    · exact ih checkedTail later

/-- Window clipping and the checked ODE error use literally the same segment
    times and fast affine candidate. -/
theorem traceWindowStage_segment {step : TraceStep} {piece : Segment}
    (count : step.stage.fastPoints.length = step.stage.ratio + 1)
    (member : piece ∈ (traceWindowStage step).segments) :
    ∃ segment ∈ step.stage.segments step.previous.value,
      piece.time = ⟨segment.start, segment.finish⟩ ∧
      ∀ time : ℝ, piece.valueReal time = (segment.realAt time).2 := by
  obtain ⟨⟨⟨left, right⟩, index⟩, present, equal⟩ := List.mem_map.mp member
  let segment := step.stage.microSegment step.previous.value index left right
  have inStage : segment ∈ step.stage.segments step.previous.value :=
    List.mem_map.mpr ⟨((left, right), index), present, rfl⟩
  have ratio : step.stage.fastPoints.length - 1 = step.stage.ratio := by omega
  have duration : (traceWindowStage step).step = (step.stage.finish - step.stage.start) / (step.stage.ratio : ℚ) := by
    simp only [Stage.step, traceWindowStage, ratio]
  have atStart : (traceWindowStage step).knot index = segment.start := by
    unfold Stage.knot
    rw [duration]
    rfl
  have atFinish : (traceWindowStage step).knot (index + 1) = segment.finish := by
    unfold Stage.knot
    rw [duration, Nat.cast_add, Nat.cast_one]
    rfl
  have span : (traceWindowStage step).knot (index + 1) - (traceWindowStage step).knot index =
      (traceWindowStage step).step := by
    simp only [Stage.knot, Nat.cast_add, Nat.cast_one]
    ring
  have times : piece.time = ⟨segment.start, segment.finish⟩ := by
    rw [← equal]
    exact congrArg₂ Interval.mk atStart atFinish
  have velocity : piece.slope = segment.velocity.fast := by
    rw [← equal]
    change (right - left) / ((traceWindowStage step).knot (index + 1) - (traceWindowStage step).knot index) = _
    rw [span, duration]
    rfl
  have point : piece.initial = segment.initial.fast := by rw [← equal]; rfl
  have start : piece.time.lower = segment.start := congrArg Interval.lower times
  refine ⟨segment, inStage, times, ?_⟩
  intro time
  have actual : (segment.realAt time).2 =
      (segment.initial.fast : ℝ) + (time - (segment.start : ℝ)) * (segment.velocity.fast : ℝ) := rfl
  rw [actual]
  simp only [Segment.valueReal, Segment.intercept, velocity, point, start, Rat.cast_sub, Rat.cast_mul]
  ring

/-- Transport the checked original schedule's continuous trajectory error
    through the same clipped segment and affine forcing map used by replay. -/
theorem checked_encloseWindow_contains_actual {hash limits bits raw}
    (checked : ScientificChainAffineSchedule.Checked hash limits bits raw)
    {solution : ℝ → RealPoint} {forcing : ℝ → ℝ}
    (laws : ∀ entry ∈ checked.source.entries,
      FollowsStage checked.source.model true entry.1 entry.2 solution forcing)
    (initial : dist checked.source.initial.value.real (solution (checked.source.initial.time : ℝ)) ≤
      (checked.source.initial.totalError : ℝ))
    {requested : Interval} {center scale offset : ℚ} {window : Window}
    (replayed : encloseWindow? (checked.trace.map traceWindowStage) requested center scale offset = some window)
    {step : TraceStep} (fromTrace : step ∈ checked.trace) {row : StageEnclosure} (selected : row ∈ window.stageEnclosures)
    {stageIndex : Nat}
    (stageReplayed : (traceWindowStage step).enclose? stageIndex ((traceWindowStage step).time.intersection requested)
      scale offset = some row)
    {piece : Segment} (fromStage : piece ∈ (traceWindowStage step).segments) {time : ℝ}
    (inPiece : piece.time.containsReal time) (inStage : (traceWindowStage step).time.containsReal time)
    (inRequest : requested.containsReal time) :
    window.forcingEnclosure.containsReal ((scale : ℝ) * (solution time).2 + offset) := by
  obtain ⟨segment, member, times, value⟩ := traceWindowStage_segment (checkedTrace_ratio checked.checked fromTrace) fromStage
  have inSegment : time ∈ Set.Icc (segment.start : ℝ) (segment.finish : ℝ) := by
    simpa only [Interval.containsReal, times] using inPiece
  have error := (checked.encloses solution forcing laws initial step fromTrace).2 segment member time inSegment inStage.2
  have fast : |(solution time).2 - piece.valueReal time| ≤ ((traceWindowStage step).stateErrorUpper : ℝ) := by
    rw [value]
    rw [Prod.dist_eq, max_le_iff] at error
    simpa only [Real.dist_eq, traceWindowStage, abs_sub_comm] using error.2
  exact encloseWindow_contains_actual_real replayed selected stageReplayed fromStage inPiece
    (Interval.intersection_contains_real inStage inRequest) fast

#print axioms Stage.enclose_contains_real
#print axioms encloseWindow_contains_actual_real
#print axioms traceWindowStage_segment
#print axioms checked_encloseWindow_contains_actual

end GeoLean.Dynamics.AffineForcingWindow
