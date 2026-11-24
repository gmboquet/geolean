import GeoLean.Proof.OneStrataAnchorScore

/-! Exact OneStrata chart and joint dated-control wire. Chart arithmetic is
conditional on the adopted physical tie and the dating authority's calibration. -/
namespace GeoLean.Proof.OneStrataRegisteredChart

open GeoLean.Wire
open GeoLean.General.TemporalTargetSource (identifier?)
open OneStrataUseSource (Interval Position)

abbrev Object := List (String × Value)

def label? : Value → Option String
  | .string text => if text.toList.any (fun c => !whitespace c) then some text else none
  | _ => none

def pin? (value : Value) : Option String := do
  let pin ← label? value
  guard (Graph.digestSyntax pin)
  return pin

def literalAt (fields : Object) (name expected : String) : Option Unit :=
  Fields.field? fields name >>= Fields.literal? expected

inductive ContactSide where
  | unique | shallower | deeper
  deriving DecidableEq

private def side? : Value → Option ContactSide
  | .string "unique" => some .unique
  | .string "shallower" => some .shallower
  | .string "deeper" => some .deeper
  | _ => none

structure Anchor where
  position : Nat
  control : String
  side : ContactSide

def anchor? (value : Value) : Option Anchor := do
  let fields ← Fields.object? ["position", "control", "side"] value
  let position ← fields.lookup "position" >>= Fields.natural? 65536
  guard (0 < position)
  return ⟨position, ← fields.lookup "control" >>= identifier?, ← fields.lookup "side" >>= side?⟩

structure Chart where
  sectionName : String
  sourceDatum : String
  targetDatum : String
  depthOrigin : ℚ
  depthScale : ℚ
  ageOrigin : ℚ

private def metreScale? : Value → Option ℚ
  | .string "metre" => some 1
  | .string "centimetre" => some (1 / 100)
  | .string "millimetre" => some (1 / 1000)
  | _ => none

private def orientation? : Value → Option ℚ
  | .string "positive-down" => some 1
  | .string "positive-up" => some (-1)
  | _ => none

def chart? (time depth : Value) : Option Chart := do
  let timeFields ← Fields.object? ["source_axis", "target_axis", "source_zero_bp_years"] time
  literalAt timeFields "source_axis" "Ma, larger is older"
  literalAt timeFields "target_axis" "calendar-year-BP1950"
  let ageOrigin ← timeFields.lookup "source_zero_bp_years" >>= Fields.rational? 96
  let depthFields ← Fields.object? ["section", "source_unit", "source_orientation", "source_datum",
    "target_axis", "target_datum", "target_depth_at_source_zero_m"] depth
  literalAt depthFields "target_axis" "metre-positive-down"
  let unit ← depthFields.lookup "source_unit" >>= metreScale?
  let orientation ← depthFields.lookup "source_orientation" >>= orientation?
  return ⟨← depthFields.lookup "section" >>= label?, ← depthFields.lookup "source_datum" >>= label?,
    ← depthFields.lookup "target_datum" >>= label?,
    ← depthFields.lookup "target_depth_at_source_zero_m" >>= Fields.rational? 96, unit * orientation, ageOrigin⟩

def Chart.depthAt (chart : Chart) (height : ℚ) : ℚ :=
  chart.depthOrigin + chart.depthScale * height

def Chart.calendarAge (chart : Chart) (ageMa : ℚ) : ℚ :=
  chart.ageOrigin + 1000000 * ageMa

theorem Chart.calendarAge_order (chart : Chart) (first second : ℚ) :
    chart.calendarAge first ≤ chart.calendarAge second ↔ first ≤ second := by
  unfold Chart.calendarAge
  constructor <;> intro h <;> linarith

def Chart.calendarPosition (chart : Chart) (position : Position) : Position :=
  { position with
    rawAge := chart.calendarAge position.rawAge
    adjustedAge := chart.calendarAge position.adjustedAge
    reportedInterval := ⟨chart.calendarAge position.reportedInterval.lower,
      chart.calendarAge position.reportedInterval.upper⟩ }

theorem Chart.calendarWidth (chart : Chart) (position : Position) :
    (chart.calendarPosition position).reportedInterval.upper -
      (chart.calendarPosition position).reportedInterval.lower =
      1000000 * (position.reportedInterval.upper - position.reportedInterval.lower) := by
  simp only [Chart.calendarPosition, Chart.calendarAge]
  ring

structure Location where
  name : String
  sectionName : String
  depth : ℚ
  side : ContactSide
  family : String
  deriving DecidableEq

def location? (value : Value) : Option Location := do
  let fields ← Fields.object? ["id", "section", "depth", "side", "family"] value
  return ⟨← fields.lookup "id" >>= identifier?, ← fields.lookup "section" >>= identifier?,
    ← fields.lookup "depth" >>= Fields.rational? 96, ← fields.lookup "side" >>= side?,
    ← fields.lookup "family" >>= identifier?⟩

inductive ChronologyRole where
  | fit | withheld | tuned
  deriving DecidableEq

def role? : Value → Option ChronologyRole
  | .string "fit" => some .fit
  | .string "withheld" => some .withheld
  | .string "tuned" => some .tuned
  | _ => none

structure ControlRef where
  name : String
  source : String
  role : ChronologyRole
  deriving DecidableEq

def controlRef? (value : Value) : Option ControlRef := do
  let fields ← Fields.object? ["id", "source", "role"] value
  return ⟨← fields.lookup "id" >>= identifier?, ← fields.lookup "source" >>= pin?,
    ← fields.lookup "role" >>= role?⟩

def calendarAxis? : Value → Option (ℚ × ℚ)
  | .string "calendar-year-BP1950" => some (0, 1)
  | .string "calendar-kyr-BP1950" => some (0, 1000)
  | .string "calendar-Myr-BP1950" => some (0, 1000000)
  | .string "year-CE" => some (1950, -1)
  | _ => none

def calendarInterval (axis : ℚ × ℚ) (band : Interval) : Interval :=
  let first := axis.1 + axis.2 * band.lower
  let last := axis.1 + axis.2 * band.upper
  ⟨min first last, max first last⟩

theorem calendarInterval_ce (band : Interval) (ordered : band.lower ≤ band.upper) :
    calendarInterval (1950, -1) band = ⟨1950 - band.upper, 1950 - band.lower⟩ := by
  have reversed : (1950 : ℚ) - band.upper ≤ 1950 - band.lower := sub_le_sub_left ordered _
  simp [calendarInterval, ← sub_eq_add_neg, min_eq_right reversed, max_eq_left reversed]

private def observation? : Value → Option Interval
  | .array [left, right] => do
    let lower ← Fields.rational? 96 left
    let upper ← Fields.rational? 96 right
    guard (lower ≤ upper)
    return ⟨lower, upper⟩
  | _ => none

structure DatedControl where
  location : Location
  calibrationGroup : String
  observation : Interval

def datedControl? (value : Value) : Option DatedControl := do
  let fields ← Fields.object? ["format", "location", "axis", "observation", "group"] value
  literalAt fields "format" "scicert-joint-dated-control/1"
  let axis ← fields.lookup "axis" >>= calendarAxis?
  let observed ← fields.lookup "observation" >>= observation?
  return ⟨← fields.lookup "location" >>= location?, ← fields.lookup "group" >>= identifier?,
    calendarInterval axis observed⟩

end GeoLean.Proof.OneStrataRegisteredChart
