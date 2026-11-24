import GeoLean.Proof.OneStrataUseSource
import GeoLean.Validation.DatedControlStudy

/-! Conditional point-error and interval decisions on the frozen anchor roster.
The selected chart, exposure roster and dated release are premises supplied by
the evidence admission layer. These comparisons concern one section and chart.
-/
namespace GeoLean.Proof.OneStrataAnchorScore

open GeoLean.General (SourceIndex)
open GeoLean.Validation.DatedControls (AgeConstraint DateRole)
open OneStrataUseSource (CheckedSection Interval Position)

inductive ToleranceDecision where
  | within | outside | unresolved
  deriving DecidableEq, Repr

inductive IntervalRelationship where
  | disjoint | overlaps | encloses
  deriving DecidableEq, Repr

def absoluteError (point : ℚ) (observed : Interval) : Interval :=
  let left := observed.lower - point
  let right := point - observed.upper
  ⟨max 0 (max left right), max |left| |right|⟩

theorem absoluteError_bounds (point age : ℚ) (observed : Interval)
    (inside : observed.lower ≤ age ∧ age ≤ observed.upper) :
    (absoluteError point observed).lower ≤ |age - point| ∧
      |age - point| ≤ (absoluteError point observed).upper := by
  change max 0 (max (observed.lower - point) (point - observed.upper)) ≤ |age - point| ∧
    |age - point| ≤ max |observed.lower - point| |point - observed.upper|
  constructor
  · refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact (sub_le_sub_right inside.1 point).trans (le_abs_self _)
    · exact (sub_le_sub_left inside.2 point).trans (by rw [← neg_sub]; exact neg_le_abs _)
  · refine abs_le.mpr ⟨?_, ?_⟩
    · have limit := (neg_le_abs (observed.lower - point)).trans
        (le_max_left |observed.lower - point| |point - observed.upper|)
      linarith [inside.1]
    · have limit := (neg_le_abs (point - observed.upper)).trans
        (le_max_right |observed.lower - point| |point - observed.upper|)
      linarith [inside.2]

def toleranceDecision (error : Interval) (tolerance : ℚ) : ToleranceDecision :=
  if error.upper ≤ tolerance then .within
  else if tolerance < error.lower then .outside else .unresolved

theorem toleranceDecision_bounds (point age tolerance : ℚ) (observed : Interval)
    (inside : observed.lower ≤ age ∧ age ≤ observed.upper) :
    match toleranceDecision (absoluteError point observed) tolerance with
    | .within => |age - point| ≤ tolerance
    | .outside => tolerance < |age - point|
    | .unresolved => True := by
  have bounds := absoluteError_bounds point age observed inside
  by_cases within : (absoluteError point observed).upper ≤ tolerance
  · simpa only [toleranceDecision, if_pos within] using bounds.2.trans within
  · by_cases outside : tolerance < (absoluteError point observed).lower
    · simpa only [toleranceDecision, if_neg within, if_pos outside] using lt_of_lt_of_le outside bounds.1
    · simp [toleranceDecision, within, outside]

def relationship (reported observed : Interval) : IntervalRelationship :=
  if reported.upper < observed.lower ∨ observed.upper < reported.lower then .disjoint
  else if reported.lower ≤ observed.lower ∧ observed.upper ≤ reported.upper then .encloses else .overlaps

theorem relationship_encloses {reported observed : Interval} {age : ℚ}
    (result : relationship reported observed = .encloses)
    (inside : observed.lower ≤ age ∧ age ≤ observed.upper) : reported.lower ≤ age ∧ age ≤ reported.upper := by
  unfold relationship at result
  split at result
  · contradiction
  · split at result
    · rename_i encloses
      exact ⟨encloses.1.trans inside.1, inside.2.trans encloses.2⟩
    · contradiction

structure Criteria where
  rawTolerance : ℚ
  adjustedTolerance : ℚ
  widthLimit : ℚ
  deriving DecidableEq

structure Score where
  rawError : Interval
  adjustedError : Interval
  reportedWidth : ℚ
  rawDecision : ToleranceDecision
  adjustedDecision : ToleranceDecision
  relationship : IntervalRelationship
  withinWidth : Bool
  deriving DecidableEq

def score (position : Position) (observed : Interval) (criteria : Criteria) : Score :=
  let reported := position.reportedInterval
  let raw := absoluteError position.rawAge observed
  let adjusted := absoluteError position.adjustedAge observed
  let width := reported.upper - reported.lower
  ⟨raw, adjusted, width, toleranceDecision raw criteria.rawTolerance,
    toleranceDecision adjusted criteria.adjustedTolerance, relationship reported observed,
    decide (width ≤ criteria.widthLimit)⟩

theorem score_error_bounds (position : Position) (observed : Interval) (criteria : Criteria)
    (age : ℚ) (inside : observed.lower ≤ age ∧ age ≤ observed.upper) :
    let result := score position observed criteria
    result.rawError.lower ≤ |age - position.rawAge| ∧ |age - position.rawAge| ≤ result.rawError.upper ∧
    result.adjustedError.lower ≤ |age - position.adjustedAge| ∧ |age - position.adjustedAge| ≤ result.adjustedError.upper := by
  exact ⟨(absoluteError_bounds _ age observed inside).1, (absoluteError_bounds _ age observed inside).2,
    absoluteError_bounds _ age observed inside⟩

structure Selection where
  control : String
  specimen : SourceIndex
  role : DateRole
  position : Nat
  height : ℚ
  criteria : Criteria
  deriving DecidableEq

structure Study where
  requestDigest : String
  sectionDigest : String
  datum : SourceIndex
  adoptedAt : Nat
  targets : List Selection
  exposed : List SourceIndex

structure Reading where
  control : String
  originalSpecimen : SourceIndex
  availableAt : Option Nat
  age : Option AgeConstraint

structure Release where
  datum : SourceIndex
  publishedAt : Nat
  readings : List Reading

inductive AnchorResult where
  | absent
  | exposed
  | oneSided (upper : ℚ)
  | unresolved
  | comparison (score : Score)
  deriving DecidableEq

inductive Failure where
  | wrongSection | wrongDatum | wrongRoster | invalidCriteria | positionAbsent
  | wrongHeight | invalidChronology | invalidBand
  deriving DecidableEq, Repr

private def compareReading (study : Study) (publishedAt : Nat) (target : Selection)
    (reading : Reading) (position : Position) : Except Failure AnchorResult := do
  let criteria := target.criteria
  unless 0 ≤ criteria.rawTolerance && 0 ≤ criteria.adjustedTolerance && 0 ≤ criteria.widthLimit do
    throw .invalidCriteria
  unless position.height == target.height do throw .wrongHeight
  match reading.age, reading.availableAt with
  | none, none => return .absent
  | some age, some time =>
    unless time ≤ publishedAt do throw .invalidChronology
    if target.role != .independent || study.exposed.any (·.digest == target.specimen.digest) then
      return .exposed
    unless study.adoptedAt < time do throw .invalidChronology
    match age with
    | .bounded (lower, upper) =>
      unless lower ≤ upper do throw .invalidBand
      return .comparison (score position ⟨lower, upper⟩ criteria)
    | .atMost upper => return .oneSided upper
    | .unresolved => return .unresolved
  | _, _ => throw .invalidChronology

/-- Operate on the exact preselected position and the same complete ordered
control roster. A missing release entry cannot disappear from the denominator. -/
def compare {hash selected request sectionRaw metadata limits}
    (checked : CheckedSection hash selected request sectionRaw metadata limits)
    (study : Study) (release : Release) : Except Failure (List (String × AnchorResult)) := do
  unless study.requestDigest == selected && study.sectionDigest == checked.target.sectionDigest do
    throw .wrongSection
  unless study.datum == release.datum do throw .wrongDatum
  let identities := study.targets.map (fun target => (target.control, target.specimen))
  let controls := study.targets.map Selection.control
  let specimens := study.targets.map (fun target => target.specimen.digest)
  unless !identities.isEmpty && controls.eraseDups.length == controls.length &&
      specimens.eraseDups.length == specimens.length &&
      identities == release.readings.map (fun reading => (reading.control, reading.originalSpecimen)) do
    throw .wrongRoster
  unless study.adoptedAt < release.publishedAt do throw .invalidChronology
  (study.targets.zip release.readings).mapM fun (target, reading) => do
    let some position := checked.observed.positions.find? (·.index == target.position) | throw .positionAbsent
    let result ← compareReading study release.publishedAt target reading position
    return (target.control, result)

end GeoLean.Proof.OneStrataAnchorScore
