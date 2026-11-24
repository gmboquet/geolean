import GeoLean.Coupling.WaterCarbonFeedbackTransport
import Mathlib.Topology.Order.Compact

/-! Prevent a first physical domain exit using the checked whole-segment tube.
The derivative premises apply to an ambient path when it lies in the original box. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackContinuation

open GeoLean.Coupling.WaterCarbonFeedbackComparison (comparison_zero component scale scale_pos segmentReference segment_error_comparison)
open GeoLean.Coupling.WaterCarbonFeedbackDefect (Defects candidate candidate_normalized normalized weightedRadius)
open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model)
open GeoLean.Coupling.WaterCarbonFeedbackEnvelope (Envelope step? step_sound step_nonnegative)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Point RealPoint Segment)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked upper)
open GeoLean.Coupling.WaterCarbonFeedbackStock (State)
open GeoLean.Coupling.WaterCarbonFeedbackTransport (Stage duration stageReport physicalTube_contains)
open Set
open scoped Topology

noncomputable section

def StrictInside (model : Model) (point : RealPoint) : Prop :=
  point.1 ∈ Ioo (model.water.domain.1 : ℝ) (model.water.domain.2 : ℝ) ∧
    point.2 ∈ Ioo (model.carbon.domain.1 : ℝ) (model.carbon.domain.2 : ℝ)

theorem StrictInside.inside {model : Model} {point : RealPoint} (strict : StrictInside model point) :
    model.inDomain point :=
  ⟨⟨strict.1.1.le, strict.1.2.le⟩, ⟨strict.2.1.le, strict.2.2.le⟩⟩

theorem no_first_exit (model : Model) (path : ℝ → RealPoint) (span : ℝ)
    (cont : ContinuousOn path (Icc 0 span)) (start : StrictInside model (path 0))
    (stayStrict : ∀ t ∈ Icc 0 span, (∀ u ∈ Icc 0 t, model.inDomain (path u)) → StrictInside model (path t)) :
    ∀ t ∈ Icc 0 span, StrictInside model (path t) := by
  classical
  let openBox : Set RealPoint :=
    Ioo (model.water.domain.1 : ℝ) (model.water.domain.2 : ℝ) ×ˢ
      Ioo (model.carbon.domain.1 : ℝ) (model.carbon.domain.2 : ℝ)
  let closedBox : Set RealPoint :=
    Icc (model.water.domain.1 : ℝ) (model.water.domain.2 : ℝ) ×ˢ
      Icc (model.carbon.domain.1 : ℝ) (model.carbon.domain.2 : ℝ)
  have openRegion : IsOpen openBox := isOpen_Ioo.prod isOpen_Ioo
  have closedRegion : IsClosed closedBox := isClosed_Icc.prod isClosed_Icc
  let outside := Icc 0 span ∩ path ⁻¹' openBoxᶜ
  have closedOutside : IsClosed outside := cont.preimage_isClosed_of_isClosed isClosed_Icc openRegion.isClosed_compl
  intro t tMem
  by_contra fails
  have violation : t ∈ outside := ⟨tMem, fails⟩
  obtain ⟨first, firstMem, minimal⟩ := (isCompact_Icc.inter_right closedOutside).exists_isMinOn
    ⟨t, tMem, violation⟩ (continuous_id.continuousOn : ContinuousOn (fun t : ℝ => t) (Icc 0 span ∩ outside))
  have firstIn : first ∈ Icc 0 span := firstMem.1
  have firstOutside : ¬ StrictInside model (path first) := firstMem.2.2
  have positive : 0 < first := by
    apply lt_of_le_of_ne firstIn.1
    intro zero
    exact firstOutside (zero ▸ start)
  have earlier (u : ℝ) (uMem : u ∈ Ico 0 first) : StrictInside model (path u) := by
    by_contra failsEarlier
    have elapsed : u ∈ Icc 0 span := ⟨uMem.1, uMem.2.le.trans firstIn.2⟩
    have bad : u ∈ outside := ⟨elapsed, failsEarlier⟩
    exact uMem.2.not_ge (isMinOn_iff.mp minimal u ⟨elapsed, bad⟩)
  let closedTimes := Icc 0 span ∩ path ⁻¹' closedBox
  have closed : IsClosed closedTimes := cont.preimage_isClosed_of_isClosed isClosed_Icc closedRegion
  have prior : Ico 0 first ⊆ closedTimes := fun u hu =>
    ⟨⟨hu.1, hu.2.le.trans firstIn.2⟩, (earlier u hu).inside⟩
  have atBoundary : first ∈ closure (Ico 0 first) := by
    rw [closure_Ico positive.ne]
    exact ⟨positive.le, le_rfl⟩
  have endpointClosed : first ∈ closedTimes := closure_minimal prior closed atBoundary
  have reached (u : ℝ) (hu : u ∈ Icc 0 first) : model.inDomain (path u) := by
    rcases lt_or_eq_of_le hu.2 with before | rfl
    · exact (earlier u ⟨hu.1, before⟩).inside
    · exact endpointClosed.2
  exact firstOutside (stayStrict first firstIn reached)

def EquationInBox (model : Model) (path : ℝ → RealPoint) (span : ℝ) : Prop :=
  ContinuousOn path (Icc 0 span) ∧
    ∀ t ∈ Ioo 0 span, model.inDomain (path t) → HasDerivWithinAt path (model.rhsReal (path t)) (Ioi t) t

def SegmentEnclosure (model : Model) (segment : Segment) (bound : Envelope) (path : ℝ → RealPoint) : Prop :=
  let span : ℝ := duration segment
  (∀ t ∈ Icc 0 span, StrictInside model (path t)) ∧
  (∀ t ∈ Icc 0 span, ∀ i, |component i (path t - segmentReference segment t)| ≤ scale model i * (bound.tube : ℝ)) ∧
  ∀ i, |component i (path span - segmentReference segment span)| ≤ scale model i * (bound.endpoint : ℝ)

private theorem strict_of_tube {model : Model} {segment : Segment} (defects : Defects model segment)
    {incoming : ℚ} {bound : Envelope} (interior : (stageReport defects incoming bound).interior model = true)
    (value : RealPoint) {elapsed : ℝ} (time : elapsed ∈ Icc (0 : ℝ) (duration segment : ℝ))
    (error : ∀ i, |component i (value - segmentReference segment elapsed)| ≤ scale model i * (bound.tube : ℝ)) :
    StrictInside model value := by
  have positive : 0 < duration segment := sub_pos.mpr defects.ordered
  have water : |value.1 - (segmentReference segment elapsed).1| ≤ (bound.tube * model.water.scale : ℚ) := by
    simpa only [component, scale, Prod.fst_sub, Rat.cast_mul, mul_comm] using error .water
  have carbon : |value.2 - (segmentReference segment elapsed).2| ≤ (bound.tube * model.carbon.scale : ℚ) := by
    simpa only [component, scale, Prod.snd_sub, Rat.cast_mul, mul_comm] using error .carbon
  obtain ⟨wet, stock⟩ := physicalTube_contains model segment bound.tube positive time water carbon
  exact Stage.tube_strict interior wet stock

theorem interiorTube_encloses {model : Model} {segment : Segment} (stability : Checked model)
    (defects : Defects model segment) {incoming : ℚ} {bound : Envelope}
    (rounded : step? (upper model) (duration segment) incoming (weightedRadius model defects.radii) = some bound)
    (interior : (stageReport defects incoming bound).interior model = true) (path : ℝ → RealPoint)
    (equation : EquationInBox model path (duration segment : ℝ))
    (start : ∀ i, |component i (path 0 - segmentReference segment 0)| ≤ scale model i * (incoming : ℝ)) :
    SegmentEnclosure model segment bound path := by
  let span : ℝ := duration segment
  have positive : 0 < span := Rat.cast_pos.mpr (sub_pos.mpr defects.ordered)
  have zeroMem : (0 : ℝ) ∈ Icc 0 span := ⟨le_rfl, positive.le⟩
  have enclosure := step_sound rounded
  have tubeNonnegative : (0 : ℝ) ≤ bound.tube := Rat.cast_nonneg.mpr (step_nonnegative rounded).2
  have incomingInTube : (incoming : ℝ) ≤ bound.tube := by
    simpa only [comparison_zero] using enclosure.2 0 zeroMem
  have candidateInside (t : ℝ) (ht : t ∈ Icc 0 span) : model.inDomain (segmentReference segment t) :=
    (strict_of_tube defects interior (segmentReference segment t) ht (fun i => by
      have bound := mul_nonneg (scale_pos stability i).le tubeNonnegative
      cases i <;> simpa [component] using bound)).inside
  have startStrict : StrictInside model (path 0) := strict_of_tube defects interior (path 0) zeroMem (fun i =>
    (start i).trans (mul_le_mul_of_nonneg_left incomingInTube (scale_pos stability i).le))
  have prefixBound (finish : ℝ) (within : finish ∈ Icc 0 span)
      (inside : ∀ t ∈ Icc 0 finish, model.inDomain (path t))
      (i : State) (t : ℝ) (ht : t ∈ Icc 0 finish) :=
    segment_error_comparison stability defects path finish incoming
      (by simpa only [span, duration, Rat.cast_sub] using within.2)
      (equation.1.mono (Icc_subset_Icc_right within.2))
      (fun t ht => equation.2 t ⟨ht.1, ht.2.trans_le within.2⟩ (inside t ⟨ht.1.le, ht.2.le⟩))
      inside (fun t ht => candidateInside t ⟨ht.1, ht.2.trans within.2⟩) start i t ht
  have safe : ∀ t ∈ Icc 0 span, StrictInside model (path t) :=
    no_first_exit model path span equation.1 startStrict (fun t ht inside =>
      strict_of_tube defects interior (path t) ht (fun i =>
        (prefixBound t ht inside i t ⟨ht.1, le_rfl⟩).trans
          (mul_le_mul_of_nonneg_left (enclosure.2 t ht) (scale_pos stability i).le)))
  have fullMem : span ∈ Icc 0 span := ⟨positive.le, le_rfl⟩
  have estimate := prefixBound span fullMem (fun t ht => (safe t ht).inside)
  refine ⟨safe, ?_, ?_⟩
  · intro t ht i
    exact (estimate i t ht).trans (mul_le_mul_of_nonneg_left (enclosure.2 t ht) (scale_pos stability i).le)
  · intro i
    exact (estimate i span fullMem).trans (mul_le_mul_of_nonneg_left enclosure.1 (scale_pos stability i).le)

@[simp] theorem segmentReference_zero (segment : Segment) :
    segmentReference segment 0 = Point.real segment.left := by
  simp [segmentReference, candidate, Point.real]

theorem segmentReference_finish (segment : Segment) (ordered : 0 < duration segment) :
    segmentReference segment (duration segment : ℝ) = Point.real segment.right := by
  have span : (duration segment : ℝ) ≠ 0 := (Rat.cast_pos.mpr ordered).ne'
  rw [segmentReference, candidate_normalized]
  have fraction : ((duration segment : ℝ) + (segment.interval.1 : ℝ) - segment.interval.1) /
      ((segment.interval.2 : ℝ) - segment.interval.1) = 1 := by
    rw [add_sub_cancel_right, show (segment.interval.2 : ℝ) - segment.interval.1 = (duration segment : ℝ) by
      simp only [duration, Rat.cast_sub], div_self span]
  rw [fraction]
  apply Prod.ext
  · change (segment.left.1 : ℝ) + ((segment.right.1 : ℝ) - segment.left.1) * 1 = (segment.right.1 : ℝ)
    ring
  · change (segment.left.2 : ℝ) + ((segment.right.2 : ℝ) - segment.left.2) * 1 = (segment.right.2 : ℝ)
    ring

def onSegment (path : ℝ → RealPoint) (segment : Segment) (elapsed : ℝ) : RealPoint :=
  path (elapsed + (segment.interval.1 : ℝ))

theorem shared_knot_error {model : Model} {before after : Segment} {bound : Envelope} {path : ℝ → RealPoint}
    (ordered : 0 < duration before) (clock : before.interval.2 = after.interval.1) (sample : before.right = after.left)
    (previous : SegmentEnclosure model before bound (onSegment path before)) (i : State) :
    |component i (onSegment path after 0 - segmentReference after 0)| ≤ scale model i * (bound.endpoint : ℝ) := by
  have same : onSegment path before (duration before : ℝ) = onSegment path after 0 := by
    simp [onSegment, duration, Rat.cast_sub, clock]
  have endpoint := previous.2.2 i
  change |component i (onSegment path before (duration before : ℝ) - segmentReference before (duration before : ℝ))| ≤ _ at endpoint
  simpa only [same, segmentReference_finish before ordered, sample, segmentReference_zero] using endpoint

end
end GeoLean.Coupling.WaterCarbonFeedbackContinuation
