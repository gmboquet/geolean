import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The selected retrospective two-row perimeter result uses one shared
persistence-origin error. Physical calibration and approved perimeter
selection are host premises. -/
namespace GeoLean.Wildfire.R02.SharedOriginPerimeterMAE

open GeoLean.Wire GeoLean.Wire.Fields

abbrev Band := ℚ × ℚ

def Contains (band : Band) (value : ℚ) : Prop :=
  band.1 ≤ value ∧ value ≤ band.2

def nominalMAE (d₁ d₂ : ℚ) : ℚ := (|d₁| + |d₂|) / 2

def realizedMAE (d₁ d₂ originError firstTargetError secondTargetError : ℚ) : ℚ :=
  (|d₁ - originError - firstTargetError| + |d₂ - originError - secondTargetError|) / 2

def sharedBand (d₁ d₂ originRadius targetRadius : ℚ) : Band :=
  (max 0 (|d₁ - d₂| / 2 - targetRadius),
    max (|d₁ + d₂| + 2 * originRadius) |d₁ - d₂| / 2 + targetRadius)

/-- Adding the same release offset to the origin and compared observation
preserves their exact signed error. -/
theorem sharedReleaseCancels (origin observation offset : ℚ) :
    (origin + offset) - (observation + offset) = origin - observation := by
  ring

private theorem absPair_le_max (a b : ℚ) : |a| + |b| ≤ max |a + b| |a - b| := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb]
    exact (le_abs_self _).trans (le_max_left _ _)
  · rw [abs_of_nonneg ha, abs_of_nonpos (le_of_not_ge hb), ← sub_eq_add_neg]
    exact (le_abs_self _).trans (le_max_right _ _)
  · rw [abs_of_nonpos (le_of_not_ge ha), abs_of_nonneg hb]
    calc
      -a + b = -(a - b) := by ring
      _ ≤ |a - b| := neg_le_abs _
      _ ≤ _ := le_max_right _ _
  · rw [abs_of_nonpos (le_of_not_ge ha), abs_of_nonpos (le_of_not_ge hb)]
    calc
      -a + -b = -(a + b) := by ring
      _ ≤ |a + b| := neg_le_abs _
      _ ≤ _ := le_max_left _ _

private theorem sharedBand_contains {d₁ d₂ b r s u v : ℚ}
    (origin : |s| ≤ b) (first : |u| ≤ r) (second : |v| ≤ r) :
    Contains (sharedBand d₁ d₂ b r) (realizedMAE d₁ d₂ s u v) := by
  let e₁ := d₁ - s - u
  let e₂ := d₂ - s - v
  change max 0 (|d₁ - d₂| / 2 - r) ≤ (|e₁| + |e₂|) / 2 ∧
    (|e₁| + |e₂|) / 2 ≤ max (|d₁ + d₂| + 2 * b) |d₁ - d₂| / 2 + r
  have lowerDifference : |d₁ - d₂| ≤ (|e₁| + |e₂|) + (|u| + |v|) := by
    calc
      |d₁ - d₂| = |(e₁ - e₂) + (u - v)| := by congr 1; dsimp [e₁, e₂]; ring
      _ ≤ |e₁ - e₂| + |u - v| := abs_add_le _ _
      _ ≤ (|e₁| + |e₂|) + (|u| + |v|) := add_le_add (abs_sub _ _) (abs_sub _ _)
  refine ⟨max_le ?_ ?_, ?_⟩
  · linarith [abs_nonneg e₁, abs_nonneg e₂]
  · linarith
  · have e1upper : |e₁| ≤ |d₁ - s| + r := (abs_sub _ _).trans (add_le_add_left first _)
    have e2upper : |e₂| ≤ |d₂ - s| + r := (abs_sub _ _).trans (add_le_add_left second _)
    have sumUpper : |(d₁ - s) + (d₂ - s)| ≤ |d₁ + d₂| + 2 * b := by
      calc
        |(d₁ - s) + (d₂ - s)| = |(d₁ + d₂) - s - s| := by congr 1; ring
        _ ≤ |(d₁ + d₂) - s| + |s| := abs_sub _ _
        _ ≤ (|d₁ + d₂| + |s|) + |s| := add_le_add_right (abs_sub _ _) _
        _ ≤ _ := by linarith
    have difference : (d₁ - s) - (d₂ - s) = d₁ - d₂ := by ring
    have both := absPair_le_max (d₁ - s) (d₂ - s)
    rw [difference] at both
    have bound := both.trans (max_le_max sumUpper (le_refl _))
    linarith

inductive Decision where
  | within
  | rejected
  | openDecision
  deriving DecidableEq, Repr

def classify (bounds : Band) (tolerance : ℚ) : Decision :=
  if bounds.2 ≤ tolerance then .within
  else if tolerance < bounds.1 then .rejected else .openDecision

private theorem classify_rejected {bounds : Band} {tolerance : ℚ}
    (reported : classify bounds tolerance = .rejected) : tolerance < bounds.1 := by
  unfold classify at reported
  split at reported
  · contradiction
  · split at reported
    · assumption
    · contradiction

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  result : Original

structure Selected where
  request : String
  result : String

structure Parsed where
  firstError : ℚ
  secondError : ℚ
  originRadius : ℚ
  targetRadius : ℚ
  tolerance : ℚ
  nominal : ℚ
  reported : Band
  decision : Decision

private def at? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def matchField (first second : Value) (name : String) : Option Unit := do
  let expected ← at? first name
  let actual ← at? second name
  same (Canonical.normalize expected = Canonical.normalize actual)

private def radius? (value : Value) : Option ℚ := do
  let q ← rational? 64 value
  same (0 ≤ q)
  return q

private def decision? : Value → Option Decision
  | .string "LOCAL_DECISION_VERIFIED" => some .within
  | .string "REJECTED" => some .rejected
  | .string "OPEN" => some .openDecision
  | _ => none

private def withinFlag : Decision → Value
  | .within => .bool true
  | .rejected => .bool false
  | .openDecision => .null

private def pins := ["catalog_digest", "layer_digest", "observations_digest", "baseline_digest"]
private def observationChannels := ["shared_release_offset", "calibration_residual", "holdout_residual"]
private def forecastChannels := ["numerical", "coupling", "structural", "surrogate", "inference"]
private def model := "shared-release-offset-and-reused-baseline-error/v1"

private def scoringRow (origin : ℚ) (value : Value) : Option (Int × ℚ × ℚ) := do
  let fields ← object? ["object_id", "polygon_utc", "elapsed_hours", "observed_acres",
    "predicted_acres", "signed_error_acres", "source"] value
  let get := field? fields
  let .integer objectId ← get "object_id" | none
  let .string _ ← get "polygon_utc" | none
  let .string _ ← get "source" | none
  let elapsed ← get "elapsed_hours" >>= rational? 4096
  let observed ← get "observed_acres" >>= rational? 4096
  let predicted ← get "predicted_acres" >>= rational? 4096
  let signed ← get "signed_error_acres" >>= rational? 4096
  same (0 < elapsed ∧ 0 < observed ∧ predicted = origin ∧ signed = origin - observed)
  return (objectId, elapsed, signed)

private def decodeScope (documents : Documents) (limits : Limits) : Option Parsed := do
  let request ← decodeBytes some documents.request.bytes limits
  let envelope ← decodeBytes some documents.result.bytes limits
  let _ ← object? (["format", "incident_id", "origin_utc", "end_utc", "method", "unit",
    "maximum_mae_acres", "uncertainty"] ++ pins) request
  at? request "format" >>= literal? "scicert-wildfire-perimeter-request/2"
  at? request "method" >>= literal? "Infrared Image"
  at? request "unit" >>= literal? "GIS acres"
  let sourceRoots ← pins.mapM fun key => do
    let .string digest ← at? request key | none
    same (Graph.digestSyntax digest = true)
    return digest
  same ((documents.request.measuredDigest :: documents.result.measuredDigest :: sourceRoots).Nodup)
  let _ ← object? ["status", "empirical_decision", "wildfire_perimeters"] envelope
  at? envelope "empirical_decision" >>= literal? "OPEN"
  let decision ← at? envelope "status" >>= decision?
  let result ← at? envelope "wildfire_perimeters"
  at? result "format" >>= literal? "scicert-wildfire-perimeter-result/2"
  at? result "request_digest" >>= literal? documents.request.measuredDigest
  let _ ← (pins ++ ["incident_id", "origin_utc", "method", "unit", "maximum_mae_acres"]).mapM
    (matchField request result)
  let endTime ← at? request "end_utc"
  same (at? result "end_utc_exclusive" = some endTime)
  at? result "measurement" >>= literal? "AREA_ENCLOSED_BY_ARCHIVED_FIRE_PERIMETER"
  at? result "area_field" >>= literal? "poly_GISAcres"
  at? result "time_field" >>= literal? "poly_PolygonDateTime"
  same (at? result "independent_fires" = some (.integer 1) ∧
    at? result "retrospective_public_evaluation" = some (.bool true) ∧
    at? result "operational_issue_time_verified" = some (.bool false) ∧
    at? result "spread_geometry_validated" = some (.bool false) ∧
    at? result "uncertainty_quantified" = some (.bool true) ∧
    at? result "scientific_qualification_established" = some (.bool false))
  let origin ← at? result "origin_acres" >>= rational? 4096
  let .integer originId ← at? result "origin_object_id" | none
  same (0 < origin)
  let .array [first, second] ← at? result "held_out" | none
  let (firstId, firstTime, d₁) ← scoringRow origin first
  let (secondId, secondTime, d₂) ← scoringRow origin second
  same ([originId, firstId, secondId].Nodup ∧ firstTime < secondTime)
  let uncertainty ← at? request "uncertainty"
  let _ ← object? ["model", "observation_radii", "forecast_radii"] uncertainty
  at? uncertainty "model" >>= literal? model
  let observations ← at? uncertainty "observation_radii" >>= object? observationChannels
  let forecast ← at? uncertainty "forecast_radii" >>= object? forecastChannels
  let _ ← match ← field? observations "shared_release_offset" with
    | .null => some ()
    | value => radius? value *> some ()
  let b ← field? observations "calibration_residual" >>= radius?
  let target ← field? observations "holdout_residual" >>= radius?
  let extra ← forecastChannels.mapM fun channel => field? forecast channel >>= radius?
  same (|(d₁ + d₂) / 2| ≤ b)
  let requested ← at? request "maximum_mae_acres" >>= rational? 4096
  same (0 ≤ requested)
  let report ← at? result "uncertainty"
  let _ ← ["model", "observation_radii", "forecast_radii"].mapM (matchField uncertainty report)
  at? report "shared_release_offset_effect" >>= literal? "0/1"
  same (at? report "baseline_error_shared_across_holdout" = some (.bool true) ∧
    at? report "missing_error_channels" = some (.array []) ∧
    at? report "empirical_error_calibration_established" = some (.bool false) ∧
    at? report "within_tolerance" = some (withinFlag decision))
  let fields ← at? report "mae_enclosure" >>= object? ["lower", "upper"]
  let lower ← field? fields "lower" >>= rational? 4096
  let upper ← field? fields "upper" >>= rational? 4096
  let nominal ← at? result "mean_absolute_error_acres" >>= rational? 4096
  return ⟨d₁, d₂, b, target + extra.sum, requested, nominal, (lower, upper), decision⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  parsed : Parsed
  originals_exact : documents.request.measuredDigest = selected.request ∧ documents.result.measuredDigest = selected.result
  scope_exact : decodeScope documents limits = some parsed
  nominal_exact : parsed.nominal = nominalMAE parsed.firstError parsed.secondError
  bounds_exact : parsed.reported = sharedBand parsed.firstError parsed.secondError parsed.originRadius parsed.targetRadius
  decision_exact : parsed.decision = classify parsed.reported parsed.tolerance

inductive Failure where
  | originalMismatch
  | scopeRejected
  | scoreMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if original : documents.request.measuredDigest = selected.request ∧ documents.result.measuredDigest = selected.result then
    if [selected.request, selected.result].all Graph.digestSyntax = true then
      match decoded : decodeScope documents limits with
      | none => .error .scopeRejected
      | some parsed =>
        if expected : parsed.nominal = nominalMAE parsed.firstError parsed.secondError ∧
            parsed.reported = sharedBand parsed.firstError parsed.secondError parsed.originRadius parsed.targetRadius ∧
            parsed.decision = classify parsed.reported parsed.tolerance then
          .ok ⟨parsed, original, decoded, expected.1, expected.2.1, expected.2.2⟩
        else .error .scoreMismatch
    else .error .originalMismatch
  else .error .originalMismatch

theorem Checked.mae_enclosed {selected documents limits} (checked : Checked selected documents limits)
    {originError first second : ℚ} (origin : |originError| ≤ checked.parsed.originRadius)
    (firstBound : |first| ≤ checked.parsed.targetRadius) (secondBound : |second| ≤ checked.parsed.targetRadius) :
    Contains checked.parsed.reported (realizedMAE checked.parsed.firstError checked.parsed.secondError originError first second) := by
  rw [checked.bounds_exact]
  exact sharedBand_contains origin firstBound secondBound

theorem Checked.rejected_sound {selected documents limits} (checked : Checked selected documents limits)
    {originError first second : ℚ} (origin : |originError| ≤ checked.parsed.originRadius)
    (firstBound : |first| ≤ checked.parsed.targetRadius) (secondBound : |second| ≤ checked.parsed.targetRadius)
    (rejected : checked.parsed.decision = .rejected) :
    checked.parsed.tolerance < realizedMAE checked.parsed.firstError checked.parsed.secondError originError first second := by
  rw [checked.decision_exact] at rejected
  exact (classify_rejected rejected).trans_le (checked.mae_enclosed origin firstBound secondBound).1

#print axioms sharedReleaseCancels
#print axioms Checked.mae_enclosed
#print axioms Checked.rejected_sound
end GeoLean.Wildfire.R02.SharedOriginPerimeterMAE
