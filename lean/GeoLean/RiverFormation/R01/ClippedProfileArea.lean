import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring

/-! Nominal repeat-survey geometry on one admitted common station interval.
The host selects and authenticates the survey, extraction, and no-change reference.
The finite replay independently computes the signed area and reference decision. -/
namespace GeoLean.RiverFormation.R01.ClippedProfileArea

open GeoLean.Wire GeoLean.Wire.Fields

structure Station where
  x : ℚ
  z : ℚ

structure Profile where
  first : Station
  rest : List Station

def Station.shift (offset : ℚ) (p : Station) : Station := ⟨p.x, p.z + offset⟩

def Profile.shift (offset : ℚ) (p : Profile) : Profile :=
  ⟨p.first.shift offset, p.rest.map (Station.shift offset)⟩

private def lastStation (first : Station) : List Station → ℚ
  | [] => first.x
  | next :: rest => lastStation next rest

private def increasing (first : Station) : List Station → Bool
  | [] => true
  | next :: rest => decide (first.x < next.x) && increasing next rest

def Profile.covers (profile : Profile) (left right : ℚ) : Prop :=
  profile.first.x ≤ left ∧ right ≤ lastStation profile.first profile.rest

instance (profile : Profile) (left right : ℚ) : Decidable (profile.covers left right) :=
  inferInstanceAs (Decidable (_ ∧ _))

private def clip (left right x : ℚ) : ℚ := max left (min right x)

private def segmentArea (left right : ℚ) (first next : Station) : ℚ :=
  let lo := clip left right first.x
  let hi := clip left right next.x
  (hi - lo) * (first.z + (next.z - first.z) * ((lo + hi) / 2 - first.x) / (next.x - first.x))

/-- Clamping both endpoints gives the same contribution as ignoring an empty intersection. -/
theorem segmentArea_intersection (left right : ℚ) (first next : Station)
    (interval : left < right) (stations : first.x < next.x) :
    segmentArea left right first next =
      (let lo := max left first.x
       let hi := min right next.x
       if lo < hi then
         (hi - lo) * (first.z + (next.z - first.z) * ((lo + hi) / 2 - first.x) / (next.x - first.x))
       else 0) := by
  by_cases after : right ≤ first.x
  · have rightNext : right ≤ next.x := after.trans stations.le
    simp only [segmentArea, clip, min_eq_left after, min_eq_left rightNext, max_eq_right interval.le,
      max_eq_right (interval.le.trans after), sub_self, zero_mul, not_lt_of_ge after, if_false]
  by_cases before : next.x ≤ left
  · have firstLeft : first.x ≤ left := stations.le.trans before
    have nextRight : next.x ≤ right := before.trans interval.le
    simp only [segmentArea, clip, min_eq_right (firstLeft.trans interval.le), min_eq_right nextRight,
      max_eq_left firstLeft, max_eq_left before, sub_self, zero_mul, not_lt_of_ge before, if_false]
  have firstRight : first.x < right := lt_of_not_ge after
  have leftNext : left < next.x := lt_of_not_ge before
  have hit : max left first.x < min right next.x :=
    lt_min (max_lt interval firstRight) (max_lt leftNext stations)
  simp [segmentArea, clip, min_eq_right firstRight.le, max_eq_right (lt_min interval leftNext).le, hit]

private def areaFrom (left right : ℚ) (first : Station) : List Station → ℚ
  | [] => 0
  | next :: rest => segmentArea left right first next + areaFrom left right next rest

def Profile.area (profile : Profile) (left right : ℚ) : ℚ :=
  areaFrom left right profile.first profile.rest

def signedChange (baseline target : Profile) (left right : ℚ) : ℚ :=
  target.area left right - baseline.area left right

private theorem segmentArea_shift (left right offset : ℚ) (first next : Station) :
    segmentArea left right (first.shift offset) (next.shift offset) =
      segmentArea left right first next + offset * (clip left right next.x - clip left right first.x) := by
  simp only [segmentArea, Station.shift, add_sub_add_right_eq_sub]
  rw [add_assoc, add_comm offset, ← add_assoc, mul_add, mul_comm _ offset]

private theorem areaFrom_shift (left right offset : ℚ) (first : Station) (rest : List Station) :
    areaFrom left right (first.shift offset) (rest.map (Station.shift offset)) =
      areaFrom left right first rest + offset * (clip left right (lastStation first rest) - clip left right first.x) := by
  induction rest generalizing first with
  | nil => simp [areaFrom, lastStation]
  | cons next rest ih =>
    simp only [List.map_cons, areaFrom, lastStation]
    rw [segmentArea_shift, ih]
    ring

private theorem area_shift (profile : Profile) (left right offset : ℚ)
    (ordered : left ≤ right) (support : profile.covers left right) :
    (profile.shift offset).area left right = profile.area left right + offset * (right - left) := by
  obtain ⟨start, finish⟩ := support
  simp only [Profile.shift, Profile.area]
  rw [areaFrom_shift]
  have lo : clip left right profile.first.x = left :=
    max_eq_left ((min_le_right right profile.first.x).trans start)
  have hi : clip left right (lastStation profile.first profile.rest) = right := by
    unfold clip
    rw [min_eq_left finish, max_eq_right ordered]
  rw [lo, hi]

/-- Separate station grids introduce no datum-change term on the same integration footprint. -/
theorem signedChange_sharedDatum (baseline target : Profile) (left right offset : ℚ)
    (ordered : left ≤ right) (baselineSupport : baseline.covers left right)
    (targetSupport : target.covers left right) :
    signedChange (baseline.shift offset) (target.shift offset) left right =
      signedChange baseline target left right := by
  simp [signedChange, area_shift baseline left right offset ordered baselineSupport,
    area_shift target left right offset ordered targetSupport]

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  table : Original
  report : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.table.measuredDigest, documents.report.measuredDigest]

structure Selected where
  pins : List String
  surveyDigest : String
  noChangePredictorDigest : String
  sectionId : String
  datum : String
  baselineDate : String
  targetDate : String
  reportLocator : String
  forecastInputRole : String

structure Score where
  observed : ℚ
  predicted : ℚ
  meanBedChange : ℚ
  absoluteError : ℚ
  withinTolerance : Bool
  deriving DecidableEq, Repr

structure Parsed where
  baseline : Profile
  target : Profile
  left : ℚ
  right : ℚ
  tolerance : ℚ
  reported : Score

def Parsed.expected (parsed : Parsed) : Score :=
  let observed := signedChange parsed.baseline parsed.target parsed.left parsed.right
  ⟨observed, 0, observed / (parsed.right - parsed.left), |observed|,
    decide (|observed| ≤ parsed.tolerance)⟩

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def trimmed (s : List Char) : List Char :=
  ((s.dropWhile Char.isWhitespace).reverse.dropWhile Char.isWhitespace).reverse

private def decimal? (signed : Bool) (s : List Char) : Option ℚ := do
  let negative := s.head? == some '-'
  same (negative = true → signed = true)
  let digits := String.mk (if negative then s.drop 1 else s)
  let [whole, fractional] := digits.splitOn "." | none
  same (0 < whole.length ∧ 0 < fractional.length ∧
    whole.toList.all Char.isDigit = true ∧ fractional.toList.all Char.isDigit = true)
  let i ← whole.toNat?
  let f ← fractional.toNat?
  let q := (i : ℚ) + (f : ℚ) / (10 : ℚ)^fractional.length
  return if negative then -q else q

private def readCell (row : List Char) (start width : Nat) (column : List Station) :
    Option (List Station) := do
  let cell := trimmed ((row.drop start).take width)
  if cell.isEmpty then return column
  let station := cell.takeWhile (!Char.isWhitespace ·)
  let elevation := trimmed (cell.drop station.length)
  let x ← decimal? true station
  let z ← decimal? false elevation
  return ⟨x, z⟩ :: column

private def readTable (bytes : List UInt8) : Option (Profile × Profile) := do
  same (bytes.length ≤ 16384)
  let text ← String.fromUTF8? ⟨bytes.toArray⟩
  let rows := (text.splitOn "\n").drop 6
  let (first, second, third, fourth) ← rows.foldlM (fun (first, second, third, fourth) line => do
    let row := line.toList
    if trimmed row = [] ∨ trimmed row = ['6', '6'] then
      return (first, second, third, fourth)
    return (← readCell row 0 23 first, ← readCell row 23 23 second,
      ← readCell row 46 25 third, ← readCell row 71 29 fourth))
      (([], [], [], []) : List Station × List Station × List Station × List Station)
  let baseline := first.reverse ++ second.reverse
  let target := third.reverse ++ fourth.reverse
  same (baseline.length = 63 ∧ target.length = 64)
  let b :: bs := baseline | none
  let t :: ts := target | none
  same (increasing b bs = true ∧ increasing t ts = true)
  return (⟨b, bs⟩, ⟨t, ts⟩)

private def scopeFields (selected : Selected) (documents : Documents) : List (String × String) :=
  [("section", selected.sectionId), ("datum", selected.datum), ("baseline_date", selected.baselineDate),
    ("target_date", selected.targetDate), ("survey_sha256", selected.surveyDigest),
    ("table_sha256", documents.table.measuredDigest)]

private def requestFields := ["format", "section", "datum", "baseline_date", "target_date", "quantity",
  "survey_sha256", "table_sha256", "candidate_policy", "station_interval_m", "max_absolute_error_m2"]

private def absentClaims := ["cutoff_initiation_verified", "reach_sediment_volume_established",
  "survey_uncertainty_propagated", "prior_outcome_exposure_known",
  "prospective_forecast_skill_established", "rsi_eligibility_established"]

private def reportFields := ["format", "section", "datum", "baseline_date", "target_date", "survey_sha256",
  "table_sha256", "predictor_sha256", "request_sha256", "report_locator", "station_interval_m",
  "baseline_survey_points", "target_survey_points", "interpolation", "forecast_input_role",
  "observed_net_infill_m2", "predicted_net_infill_m2", "mean_observed_bed_change_m", "absolute_error_m2",
  "tolerance_m2", "within_tolerance", "post_cutoff_infill"] ++ absentClaims

private def decodeScope (selected : Selected) (documents : Documents) (limits : Limits) : Option Parsed := do
  let (baseline, target) ← readTable documents.table.bytes
  let request ← decodeBytes (object? requestFields) documents.request.bytes limits
  let result ← decodeBytes (object? ["status", "river_morphology"]) documents.report.bytes limits
  let report ← field? result "river_morphology" >>= object? reportFields
  let exact := scopeFields selected documents
  let confirm := fun fields values => values.mapM (fun (name, expected) => field? fields name >>= literal? expected)
  let _ ← confirm request (exact ++ [("format", "scicert-river-cross-section-request/1"),
    ("quantity", "net signed cross-sectional infill area (m2)"), ("candidate_policy", "compare-any-conforming-source")])
  let _ ← confirm report (exact ++ [("format", "scicert-powder-river-morphology/1"),
    ("predictor_sha256", selected.noChangePredictorDigest), ("request_sha256", documents.request.measuredDigest),
    ("report_locator", selected.reportLocator), ("forecast_input_role", selected.forecastInputRole),
    ("interpolation", "piecewise linear within each survey; no extrapolation")])
  let .array [a, b] ← field? request "station_interval_m" | none
  let left ← rational? 64 a
  let right ← rational? 64 b
  let tolerance ← field? request "max_absolute_error_m2" >>= rational? 64
  same (left < right ∧ 0 ≤ tolerance ∧ baseline.covers left right ∧ target.covers left right)
  let reportedTolerance ← field? report "tolerance_m2" >>= rational? 64
  same (reportedTolerance = tolerance ∧ field? report "station_interval_m" = some (.array [a, b]) ∧
    field? report "baseline_survey_points" = some (.integer 63) ∧
    field? report "target_survey_points" = some (.integer 64) ∧
    field? report "post_cutoff_infill" = some (.bool true))
  let _ ← absentClaims.mapM (fun name => same (field? report name = some (.bool false)))
  let .bool withinTolerance ← field? report "within_tolerance" | none
  let label := if withinTolerance then "LOCAL_DECISION_VERIFIED" else "REJECTED"
  field? result "status" >>= literal? label
  let score : Score := ⟨← field? report "observed_net_infill_m2" >>= rational? 4096,
    ← field? report "predicted_net_infill_m2" >>= rational? 4096,
    ← field? report "mean_observed_bed_change_m" >>= rational? 4096,
    ← field? report "absolute_error_m2" >>= rational? 4096, withinTolerance⟩
  return ⟨baseline, target, left, right, tolerance, score⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  parsed : Parsed
  originals_exact : documents.pins = selected.pins
  scope_exact : decodeScope selected documents limits = some parsed
  score_exact : parsed.reported = parsed.expected

inductive Failure where
  | originalMismatch
  | scopeRejected
  | scoreMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  let pins := selected.pins ++ [selected.surveyDigest, selected.noChangePredictorDigest]
  if originals : documents.pins = selected.pins then
    if pins.Nodup ∧ pins.all Graph.digestSyntax = true then
      match decoded : decodeScope selected documents limits with
      | none => .error .scopeRejected
      | some parsed =>
        if score : parsed.reported = parsed.expected then .ok ⟨parsed, originals, decoded, score⟩
        else .error .scoreMismatch
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.reportedChange_exact {selected documents limits} (checked : Checked selected documents limits) :
    checked.parsed.reported.observed =
      signedChange checked.parsed.baseline checked.parsed.target checked.parsed.left checked.parsed.right :=
  congrArg Score.observed checked.score_exact

theorem Checked.noChangeDecision_sound {selected documents limits} (checked : Checked selected documents limits) :
    checked.parsed.reported.predicted = 0 ∧
      (checked.parsed.reported.withinTolerance = true ↔
        |signedChange checked.parsed.baseline checked.parsed.target checked.parsed.left checked.parsed.right| ≤
          checked.parsed.tolerance) := by
  rw [checked.score_exact]
  simp [Parsed.expected]

#print axioms signedChange_sharedDatum
#print axioms segmentArea_intersection
#print axioms Checked.reportedChange_exact
#print axioms Checked.noChangeDecision_sound

end GeoLean.RiverFormation.R01.ClippedProfileArea
