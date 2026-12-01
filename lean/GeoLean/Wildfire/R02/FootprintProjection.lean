import GeoLean.Wildfire.R02.FootprintBounds
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Decode the selected Wildfire R02 area grid and both forecast masks against
the same observation. Authenticating the sources and their acquisition and
release clocks remains the responsibility of the selecting verifier. -/

namespace GeoLean.Wildfire.R02.FootprintProjection

open GeoLean.Wire GeoLean.Wire.Fields
open FootprintBounds (State Cell Report compare)

structure Original where
  bytes : List UInt8
  measuredDigest : String

structure Documents (α : Type) where
  registration : α
  grid : α
  candidate : α
  reference : α
  observation : α

def Documents.values (docs : Documents α) : List α :=
  [docs.registration, docs.grid, docs.candidate, docs.reference, docs.observation]

structure LimitsForChecks where
  minimumIoU : ℚ
  maximumMissed : ℚ
  maximumExtra : ℚ
  maximumUnresolved : ℚ
  deriving DecidableEq, Repr

inductive Decision where
  | within
  | adverse
  | unresolved
  deriving DecidableEq, Repr

structure Assessed where
  area : Report
  overlap : Decision
  missed : Decision
  extra : Decision
  unresolvedObservation : Decision
  overall : Decision
  deriving DecidableEq, Repr

def upperCap (lower upper cap : ℚ) : Decision :=
  if cap < lower then .adverse else if upper ≤ cap then .within else .unresolved

def assess (limits : LimitsForChecks) (report : Report) : Assessed :=
  let overlap : Decision :=
    if report.iouUpper < limits.minimumIoU then .adverse
    else if limits.minimumIoU ≤ report.iouLower then .within else .unresolved
  let missed := upperCap report.missedLower report.missedUpper limits.maximumMissed
  let extra := upperCap report.extraLower report.extraUpper limits.maximumExtra
  let unresolvedDecision := upperCap report.unresolvedObservationArea
    report.unresolvedObservationArea limits.maximumUnresolved
  let decisions := [overlap, missed, extra, unresolvedDecision]
  let overall : Decision :=
    if .adverse ∈ decisions then .adverse
    else if .unresolved ∈ decisions then .unresolved else .within
  ⟨report, overlap, missed, extra, unresolvedDecision, overall⟩

private def ensure (condition : Prop) [Decidable condition] : Option Unit :=
  if condition then some () else none

private def field (name : String) : List (String × Value) → Option Value :=
  fun fields => field? fields name

private def text? : Value → Option String
  | .string text => if text.isEmpty then none else some text
  | _ => none

private def digest? (value : Value) : Option String := do
  let text ← text? value
  ensure (Graph.digestSyntax text = true)
  return text

private def clock? : Value → Option Nat := natural? (2 ^ 256 - 1)

private def threshold? (value : Value) : Option LimitsForChecks := do
  let fields ← object? ["minimum_iou", "maximum_missed_m2", "maximum_extra_m2",
    "maximum_unresolved_observation_m2"] value
  let read := fun key => field key fields >>= rational? 256
  let iou ← read "minimum_iou"
  let missed ← read "maximum_missed_m2"
  let extra ← read "maximum_extra_m2"
  let unresolved ← read "maximum_unresolved_observation_m2"
  ensure (0 ≤ iou ∧ iou ≤ 1 ∧ 0 ≤ missed ∧ 0 ≤ extra ∧ 0 ≤ unresolved)
  return ⟨iou, missed, extra, unresolved⟩

private def axis? (value : Value) : Option (List ℚ) := do
  let edges ← array? (rational? 256) value
  ensure (2 ≤ edges.length ∧ edges.length ≤ 257)
  let widths := List.zipWith (fun x y => y - x) edges edges.tail
  ensure (widths.all (fun width => decide (0 < width)) = true)
  return widths

private def state? : Value → Option State
  | .string "inside" => some .inside
  | .string "outside" => some .outside
  | .string "unresolved" => some .unresolved
  | _ => none

private def matchFields : List String :=
  ["registration_sha256", "grid_sha256", "projection_sha256", "target_s"]

private def checkMatch (fields : List (String × Value)) (selected : Documents String)
    (projection : String) (target : Nat) : Option Unit := do
  field "registration_sha256" fields >>= literal? selected.registration
  field "grid_sha256" fields >>= literal? selected.grid
  field "projection_sha256" fields >>= literal? projection
  let actual ← field "target_s" fields >>= clock?
  ensure (actual = target)

private def forecast? (value : Value) (selected : Documents String) (projection asOf role : String)
    (issue target : Nat) : Option (String × List (List State)) := do
  let fields ← object? (matchFields ++ ["format", "role", "issued_at_s", "as_of_sha256",
    "model_sha256", "mask"]) value
  field "format" fields >>= literal? "scicert-wildfire-r02-footprint-forecast/1"
  checkMatch fields selected projection target
  field "role" fields >>= literal? role
  field "as_of_sha256" fields >>= literal? asOf
  let actualIssue ← field "issued_at_s" fields >>= clock?
  ensure (actualIssue = issue)
  let model ← field "model_sha256" fields >>= digest?
  let mask ← field "mask" fields >>= array? (array? state?)
  return (model, mask)

private def cells? (widths heights : List ℚ) (predicted observed : List (List State)) :
    Option (List Cell) := do
  ensure (predicted.length = heights.length ∧ observed.length = heights.length)
  ensure ((predicted ++ observed).all (fun row => decide (row.length = widths.length)) = true)
  return (List.zipWith (fun height (p, o) =>
    List.zipWith (fun width (f, a) => (⟨width * height, f, a⟩ : Cell)) widths (p.zip o))
    heights (predicted.zip observed)).flatten

structure Result where
  incident : String
  frame : String
  epoch : String
  issue : Nat
  target : Nat
  available : Nat
  asOf : String
  projection : String
  observedSource : String
  candidateModel : String
  referenceModel : String
  limits : LimitsForChecks
  candidate : Assessed
  reference : Assessed
  deriving DecidableEq, Repr

private def decode (docs : Documents Original) (selected : Documents String) (now : Nat)
    (limits : Limits) : Option Result := do
  let read := fun doc => decodeBytes some doc.bytes limits
  let registration ← read docs.registration >>= object?
    ["format", "scope", "issued_at_s", "target_s", "originals", "limits"]
  field "format" registration >>= literal? "scicert-wildfire-r02-footprint-registration/1"
  let scope ← field "scope" registration >>= object? ["incident_id", "frame_id", "time_epoch"]
  let incident ← field "incident_id" scope >>= text?
  let frame ← field "frame_id" scope >>= text?
  let epoch ← field "time_epoch" scope >>= text?
  let issue ← field "issued_at_s" registration >>= clock?
  let target ← field "target_s" registration >>= clock?
  ensure (issue < target ∧ target ≤ now)
  let thresholds ← field "limits" registration >>= threshold?
  let roots ← field "originals" registration >>= object? ["grid", "projection", "as_of"]
  field "grid" roots >>= literal? selected.grid
  let projection ← field "projection" roots >>= digest?
  let asOf ← field "as_of" roots >>= digest?
  let grid ← read docs.grid >>= object?
    ["format", "frame_id", "basis", "orientation", "x_edges_m", "y_edges_m"]
  field "format" grid >>= literal? "scicert-wildfire-r02-area-grid/1"
  field "frame_id" grid >>= literal? frame
  field "basis" grid >>= literal? "EQUAL_AREA_METRE"
  field "orientation" grid >>= literal? "ROWS_SOUTH_TO_NORTH_COLUMNS_WEST_TO_EAST"
  let widths ← field "x_edges_m" grid >>= axis?
  let heights ← field "y_edges_m" grid >>= axis?
  let (candidateModel, candidateMask) ← read docs.candidate >>=
    (fun value => forecast? value selected projection asOf "candidate" issue target)
  let (referenceModel, referenceMask) ← read docs.reference >>=
    (fun value => forecast? value selected projection asOf "reference" issue target)
  let observation ← read docs.observation >>= object?
    (matchFields ++ ["format", "collected_at_s", "available_at_s", "source_sha256", "mask"])
  field "format" observation >>= literal? "scicert-wildfire-r02-footprint-observation/1"
  checkMatch observation selected projection target
  let collected ← field "collected_at_s" observation >>= clock?
  let available ← field "available_at_s" observation >>= clock?
  ensure (collected = target ∧ collected ≤ available ∧ available ≤ now)
  let observedSource ← field "source_sha256" observation >>= digest?
  ensure ((selected.values ++ [projection, asOf, observedSource, candidateModel, referenceModel]).Nodup)
  let observedMask ← field "mask" observation >>= array? (array? state?)
  let candidate ← cells? widths heights candidateMask observedMask
  let reference ← cells? widths heights referenceMask observedMask
  return ⟨incident, frame, epoch, issue, target, available, asOf, projection, observedSource,
    candidateModel, referenceModel, thresholds, assess thresholds (compare candidate),
    assess thresholds (compare reference)⟩

inductive Failure where
  | originalMismatch
  | scopeRejected
  deriving DecidableEq, Repr

structure Checked (selected : Documents String) (docs : Documents Original) (now : Nat)
    (limits : Limits) where
  result : Result
  exactOriginals : docs.values.map Original.measuredDigest = selected.values
  resultFromDocuments : decode docs selected now limits = some result

def check (selected : Documents String) (docs : Documents Original) (now : Nat)
    (limits : Limits) : Except Failure (Checked selected docs now limits) :=
  if exact : docs.values.map Original.measuredDigest = selected.values then
    if selected.values.all Graph.digestSyntax then
      match projected : decode docs selected now limits with
      | none => .error .scopeRejected
      | some result => .ok ⟨result, exact, projected⟩
    else .error .originalMismatch
  else .error .originalMismatch

end GeoLean.Wildfire.R02.FootprintProjection
