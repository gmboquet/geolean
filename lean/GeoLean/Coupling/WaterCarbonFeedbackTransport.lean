import GeoLean.Coupling.WaterCarbonFeedbackEnvelope

/-! Transport the rounded radii on the registered merged trajectory. Domain
stops retain the failed tube. Growth and defect stops identify the first
segment without a usable numeric enclosure. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackTransport

open GeoLean.Coupling.WaterCarbonFeedbackComparison (segmentReference)
open GeoLean.Coupling.WaterCarbonFeedbackDefect (Defects radius weightedRadius candidate_normalized normalized)
open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model)
open GeoLean.Coupling.WaterCarbonFeedbackEnvelope (Envelope step? step_sound step_nonnegative)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Point RealPoint Segment Registered Role)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked upper)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open Set

structure Stage where
  segment : Segment
  incoming : ℚ
  componentDefects : Point
  defect : ℚ
  enclosure : Envelope
  tube : Band × Band
  deriving DecidableEq

inductive Stop where
  | complete
  | defects (interval : Band)
  | growth (interval : Band)
  | domain (interval : Band)
  deriving DecidableEq, Repr

structure Transport where
  stages : List Stage
  stop : Stop
  deriving DecidableEq

def Transport.finalRadius (transport : Transport) : Option ℚ := do
  guard (transport.stop = .complete)
  let last ← transport.stages.getLast?
  return last.enclosure.endpoint

def duration (segment : Segment) : ℚ := segment.interval.2 - segment.interval.1

private def coordinateTube (left right radius : ℚ) : Band :=
  (min left right - radius, max left right + radius)

def physicalTube (model : Model) (segment : Segment) (radius : ℚ) : Band × Band :=
  (coordinateTube segment.left.1 segment.right.1 (radius * model.water.scale),
    coordinateTube segment.left.2 segment.right.2 (radius * model.carbon.scale))

def Stage.interior (model : Model) (stage : Stage) : Bool := decide (
  model.water.domain.1 < stage.tube.1.1 ∧ stage.tube.1.2 < model.water.domain.2 ∧
  model.carbon.domain.1 < stage.tube.2.1 ∧ stage.tube.2.2 < model.carbon.domain.2)

def stageReport {model : Model} {segment : Segment} (defects : Defects model segment)
    (incoming : ℚ) (bound : Envelope) : Stage :=
  ⟨segment, incoming, defects.radii, weightedRadius model defects.radii, bound, physicalTube model segment bound.tube⟩

private def advance (model : Model) : List Segment → ℚ → Transport
  | [], _ => ⟨[], .complete⟩
  | segment :: rest, incoming =>
    match GeoLean.Coupling.WaterCarbonFeedbackDefect.check model segment with
    | none => ⟨[], .defects segment.interval⟩
    | some checked =>
      match step? (upper model) (duration segment) incoming (weightedRadius model checked.radii) with
      | none => ⟨[], .growth segment.interval⟩
      | some bound =>
        let stage := stageReport checked incoming bound
        if stage.interior model then
          let later := advance model rest bound.endpoint
          ⟨stage :: later.stages, later.stop⟩
        else ⟨[stage], .domain segment.interval⟩

-- Registered requests have point initial intervals equal to the original trajectory openings.
def transportPath (model : Model) (path : List Segment) : Transport := advance model path 0

def transport {water carbon original} (registered : Registered water carbon original) (role : Role) :
    Transport := transportPath registered.model (registered.paths role)

private theorem radius_nonnegative (polynomial : List ℚ) : 0 ≤ radius polynomial := by
  have monoBase (xs : List ℚ) (start : ℚ) : start ≤ xs.foldl max start := by
    induction xs generalizing start with
    | nil => exact le_rfl
    | cons first tail ih => exact (le_max_left start first).trans (ih (max start first))
  exact monoBase _ 0

private theorem weighted_nonnegative {model : Model} {segment : Segment} (stability : Checked model)
    (defects : Defects model segment) : 0 ≤ weightedRadius model defects.radii :=
  (div_nonneg (radius_nonnegative _) stability.waterScale.le).trans (le_max_left _ _)

inductive Sound (model : Model) : List Segment → ℚ → Transport → Prop where
  | complete (incoming : ℚ) : Sound model [] incoming ⟨[], .complete⟩
  | defects {segment rest incoming}
      (rejected : GeoLean.Coupling.WaterCarbonFeedbackDefect.check model segment = none) :
      Sound model (segment :: rest) incoming ⟨[], .defects segment.interval⟩
  | growth {segment rest incoming} (defects : Defects model segment)
      (checked : GeoLean.Coupling.WaterCarbonFeedbackDefect.check model segment = some defects)
      (valid : 0 ≤ duration segment ∧ 0 ≤ incoming ∧ 0 ≤ weightedRadius model defects.radii)
      (rejected : step? (upper model) (duration segment) incoming (weightedRadius model defects.radii) = none) :
      Sound model (segment :: rest) incoming ⟨[], .growth segment.interval⟩
  | domain {segment rest incoming bound} (defects : Defects model segment)
      (checked : GeoLean.Coupling.WaterCarbonFeedbackDefect.check model segment = some defects)
      (accepted : step? (upper model) (duration segment) incoming (weightedRadius model defects.radii) = some bound)
      (enclosed : GeoLean.Coupling.WaterCarbonFeedbackEnvelope.Sound
        (upper model) (duration segment) incoming (weightedRadius model defects.radii) bound)
      (outside : (stageReport defects incoming bound).interior model = false) :
      Sound model (segment :: rest) incoming ⟨[stageReport defects incoming bound], .domain segment.interval⟩
  | onward {segment rest incoming bound later} (defects : Defects model segment)
      (checked : GeoLean.Coupling.WaterCarbonFeedbackDefect.check model segment = some defects)
      (accepted : step? (upper model) (duration segment) incoming (weightedRadius model defects.radii) = some bound)
      (enclosed : GeoLean.Coupling.WaterCarbonFeedbackEnvelope.Sound
        (upper model) (duration segment) incoming (weightedRadius model defects.radii) bound)
      (inside : (stageReport defects incoming bound).interior model = true)
      (continued : Sound model rest bound.endpoint later) :
      Sound model (segment :: rest) incoming ⟨stageReport defects incoming bound :: later.stages, later.stop⟩

private theorem advance_sound {model : Model} (stability : Checked model) (path : List Segment)
    {incoming : ℚ} (nonnegative : 0 ≤ incoming) : Sound model path incoming (advance model path incoming) := by
  induction path generalizing incoming with
  | nil => exact .complete incoming
  | cons segment rest ih =>
    rw [advance]
    split
    · rename_i rejected
      exact .defects rejected
    · rename_i defects checked
      split
      · rename_i rejected
        have span : 0 ≤ duration segment := sub_nonneg.mpr defects.ordered.le
        exact .growth defects checked ⟨span, nonnegative, weighted_nonnegative stability defects⟩ rejected
      · rename_i bound accepted
        dsimp only
        split
        · rename_i inside
          exact .onward defects checked accepted (step_sound accepted) inside (ih (step_nonnegative accepted).1)
        · rename_i outside
          exact .domain defects checked accepted (step_sound accepted) (Bool.eq_false_of_not_eq_true outside)

theorem transport_sound {water carbon original} (registered : Registered water carbon original)
    (stability : Checked registered.model) (role : Role) :
    Sound registered.model (registered.paths role) 0 (transport registered role) :=
  advance_sound stability (registered.paths role) le_rfl

theorem transportPath_sound {model : Model} (stability : Checked model) (path : List Segment) :
    Sound model path 0 (transportPath model path) := advance_sound stability path le_rfl

theorem Sound.complete_covers {model : Model} {path : List Segment} {incoming : ℚ} {result : Transport}
    (certificate : Sound model path incoming result) (complete : result.stop = .complete) :
    result.stages.map Stage.segment = path ∧ ∀ stage ∈ result.stages, stage.interior model = true := by
  induction certificate with
  | complete => simp
  | defects => contradiction
  | growth => contradiction
  | domain => contradiction
  | onward defects _ _ _ inside _ ih =>
    obtain ⟨path, stages⟩ := ih complete
    simp only [List.map_cons, stageReport, path, List.mem_cons, forall_eq_or_imp]
    exact ⟨True.intro, inside, stages⟩

private theorem coordinate_contains {left right radius : ℚ} {phase actual : ℝ}
    (inside : 0 ≤ phase ∧ phase ≤ 1)
    (error : |actual - ((left : ℝ) + ((right : ℝ) - left) * phase)| ≤ (radius : ℝ)) :
    actual ∈ realBand (coordinateTube left right radius) := by
  have remainder := sub_nonneg.mpr inside.2
  have lower := add_le_add
    (mul_le_mul_of_nonneg_left (min_le_left (left : ℝ) (right : ℝ)) remainder)
    (mul_le_mul_of_nonneg_left (min_le_right (left : ℝ) (right : ℝ)) inside.1)
  have upper := add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left (left : ℝ) (right : ℝ)) remainder)
    (mul_le_mul_of_nonneg_left (le_max_right (left : ℝ) (right : ℝ)) inside.1)
  obtain ⟨below, above⟩ := abs_le.mp error
  simp only [realBand, mem_Icc, coordinateTube, Rat.cast_min, Rat.cast_max, Rat.cast_add, Rat.cast_sub]
  exact ⟨by nlinarith only [lower, below], by nlinarith only [upper, above]⟩

theorem physicalTube_contains (model : Model) (segment : Segment) (radius : ℚ) {elapsed : ℝ} {value : RealPoint}
    (positive : 0 < duration segment) (time : elapsed ∈ Icc (0 : ℝ) (duration segment : ℝ))
    (water : |value.1 - (segmentReference segment elapsed).1| ≤ (radius * model.water.scale : ℚ))
    (carbon : |value.2 - (segmentReference segment elapsed).2| ≤ (radius * model.carbon.scale : ℚ)) :
    value.1 ∈ realBand (physicalTube model segment radius).1 ∧
      value.2 ∈ realBand (physicalTube model segment radius).2 := by
  let phase := elapsed / (duration segment : ℝ)
  have span : (0 : ℝ) < (duration segment : ℝ) := Rat.cast_pos.mpr positive
  have unit : 0 ≤ phase ∧ phase ≤ 1 := ⟨div_nonneg time.1 span.le, (div_le_one₀ span).mpr time.2⟩
  have reference : segmentReference segment elapsed = normalized segment phase := by
    rw [segmentReference, candidate_normalized]
    simp only [add_sub_cancel_right, phase, duration, Rat.cast_sub]
  rw [reference] at water carbon
  exact ⟨coordinate_contains unit water, coordinate_contains unit carbon⟩

theorem Stage.tube_strict {model : Model} {stage : Stage} (checked : stage.interior model = true)
    {value : RealPoint} (water : value.1 ∈ realBand stage.tube.1) (carbon : value.2 ∈ realBand stage.tube.2) :
    value.1 ∈ Ioo (model.water.domain.1 : ℝ) (model.water.domain.2 : ℝ) ∧
      value.2 ∈ Ioo (model.carbon.domain.1 : ℝ) (model.carbon.domain.2 : ℝ) := by
  obtain ⟨wlo, whi, clo, chi⟩ := of_decide_eq_true checked
  exact ⟨⟨lt_of_lt_of_le (Rat.cast_lt.mpr wlo) water.1,
      lt_of_le_of_lt water.2 (Rat.cast_lt.mpr whi)⟩,
    ⟨lt_of_lt_of_le (Rat.cast_lt.mpr clo) carbon.1,
      lt_of_le_of_lt carbon.2 (Rat.cast_lt.mpr chi)⟩⟩

end GeoLean.Coupling.WaterCarbonFeedbackTransport
