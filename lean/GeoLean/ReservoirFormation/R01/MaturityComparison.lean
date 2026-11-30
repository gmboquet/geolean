import GeoLean.Wire.CanonicalValue
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes
import GeoLean.Wire.ValueEquality
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact maturity error bounds and decision for a retained union of forecasts.
The decoded forecast, observation, and tolerance are conditioned on the
host-authenticated registration and release; the error proof does not establish
the Arrhenius model, physical support or calibration premises. -/
namespace GeoLean.ReservoirFormation.R01.MaturityComparison

open GeoLean.Wire GeoLean.Wire.Fields

theorem pointwise_bounds {a b c d x y : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    max 0 (max (a - d) (c - b)) ≤ |x - y| ∧ |x - y| ≤ max |a - d| |b - c| := by
  constructor
  · refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact le_trans (by linarith [hx.1, hy.2] : a - d ≤ x - y) (le_abs_self _)
    · exact le_trans (by linarith [hx.2, hy.1] : c - b ≤ -(x - y)) (neg_le_abs _)
  · refine abs_le.mpr ⟨?_, ?_⟩
    · have bound := le_trans (neg_le_abs (a - d)) (le_max_left |a - d| |b - c|)
      linarith [hx.1, hy.2]
    · exact le_trans (by linarith [hx.2, hy.1] : x - y ≤ b - c)
        (le_trans (le_abs_self _) (le_max_right _ _))

structure Band where
  lower : ℚ
  upper : ℚ
  deriving Repr, DecidableEq

def Band.contains (band : Band) (value : ℝ) : Prop :=
  (band.lower : ℝ) ≤ value ∧ value ≤ (band.upper : ℝ)

def Band.distance (prediction observed : Band) : Band :=
  ⟨max 0 (max (prediction.lower - observed.upper) (observed.lower - prediction.upper)),
    max |prediction.lower - observed.upper| |prediction.upper - observed.lower|⟩

def Band.cover (first second : Band) : Band :=
  ⟨min first.lower second.lower, max first.upper second.upper⟩

theorem Band.distance_sound {prediction observed : Band} {x y : ℝ}
    (hx : prediction.contains x) (hy : observed.contains y) :
    (prediction.distance observed).contains |x - y| := by
  simpa [distance, contains, Rat.cast_max, Rat.cast_abs] using pointwise_bounds hx hy

theorem Band.cover_left {first second : Band} {x : ℝ} (hx : first.contains x) :
    (first.cover second).contains x := by
  exact ⟨le_trans (by exact_mod_cast min_le_left first.lower second.lower) hx.1,
    le_trans hx.2 (by exact_mod_cast le_max_left first.upper second.upper)⟩

theorem Band.cover_right {first second : Band} {x : ℝ} (hx : second.contains x) :
    (first.cover second).contains x := by
  exact ⟨le_trans (by exact_mod_cast min_le_right first.lower second.lower) hx.1,
    le_trans hx.2 (by exact_mod_cast le_max_right first.upper second.upper)⟩

def unionError (observed : Band) (first : Band) : List Band → Band
  | [] => first.distance observed
  | next :: tail => (first.distance observed).cover (unionError observed next tail)

theorem unionError_sound {observed prediction first : Band} {tail : List Band} {x y : ℝ}
    (member : prediction ∈ first :: tail) (hx : prediction.contains x) (hy : observed.contains y) :
    (unionError observed first tail).contains |x - y| := by
  induction tail generalizing first with
  | nil =>
    have same : prediction = first := by simpa using member
    subst prediction
    exact Band.distance_sound hx hy
  | cons next tail ih =>
    rcases List.mem_cons.mp member with same | rest
    · subst prediction
      exact Band.cover_left (Band.distance_sound hx hy)
    · exact Band.cover_right (ih rest)

def errorFor (observed : Band) : List Band → Option Band
  | [] => none
  | first :: tail => some (unionError observed first tail)

theorem retained_error_sound {prediction observed enclosure : Band} {predictions : List Band} {x y : ℝ}
    (checked : errorFor observed predictions = some enclosure) (member : prediction ∈ predictions)
    (hx : prediction.contains x) (hy : observed.contains y) : enclosure.contains |x - y| := by
  cases predictions with
  | nil => simp [errorFor] at checked
  | cons first tail =>
    simp only [errorFor, Option.some.injEq] at checked
    subst enclosure
    exact unionError_sound member hx hy

inductive Verdict where
  | within | outside | unresolved | excluded
  deriving Repr, DecidableEq

def Verdict.text : Verdict → String
  | .within => "WITHIN_TOLERANCE"
  | .outside => "OUTSIDE_TOLERANCE"
  | .unresolved => "UNRESOLVED"
  | .excluded => "EXCLUDED_BY_FIT"

def score (limit : ℚ) (band : Option Band) : Verdict :=
  match band with
  | none => .unresolved
  | some e => if e.upper ≤ limit then .within else if limit < e.lower then .outside else .unresolved

theorem score_within {limit : ℚ} {enclosure : Band} {value : ℝ}
    (verdict : score limit (some enclosure) = .within) (bound : enclosure.contains value) :
    value ≤ (limit : ℝ) := by
  by_cases h : enclosure.upper ≤ limit
  · exact le_trans bound.2 (by exact_mod_cast h)
  · simp [score, h] at verdict
    split at verdict <;> contradiction

theorem score_outside {limit : ℚ} {enclosure : Band} {value : ℝ}
    (verdict : score limit (some enclosure) = .outside) (bound : enclosure.contains value) :
    (limit : ℝ) < value := by
  by_cases h : enclosure.upper ≤ limit
  · simp [score, h] at verdict
  · by_cases low : limit < enclosure.lower
    · exact lt_of_lt_of_le (by exact_mod_cast low) bound.1
    · simp [score, h, low] at verdict

structure Original where
  digest : String
  bytes : List UInt8

structure Originals where
  registration : Original
  forecast : Original
  assay : Original
  review : Original

def Originals.pins (inputs : Originals) : List String :=
  [inputs.registration.digest, inputs.forecast.digest, inputs.assay.digest, inputs.review.digest]

structure Selected where
  pins : List String
  proofRequest : String
  thermalRequest : String
  selection : String
  trust : String
  sourceDigest : String
  buildDigest : String
  registryDigest : String
  resultDigest : String

structure Scenario where
  dated : String
  thermal : String
  predictions : List Band
  excluded : Bool
  deriving Repr

def Scenario.decision (observed : Band) (limit : ℚ) (row : Scenario) : Verdict :=
  if row.excluded then .excluded else score limit (errorFor observed row.predictions)

structure Projection where
  registeredLimit : ℚ
  observed : Band
  scenarios : List Scenario
  deriving Repr

def Projection.decision (projection : Projection) : Verdict :=
  let live := (projection.scenarios.map (Scenario.decision projection.observed projection.registeredLimit)).filter
    (fun d => decide (d ≠ .excluded))
  match live with
  | [] => .unresolved
  | first :: rest => if rest.all (fun d => decide (d = first)) then first else .unresolved

private abbrev Object := List (String × Value)

private def keyed? : Value → Option Object
  | .object fields => if (fields.map Prod.fst).Nodup then some fields else none
  | _ => none

private def named (fields : Object) (name value : String) : Option Unit :=
  field? fields name >>= literal? value

private def same (left right : Value) : Bool :=
  Canonical.valueEq (Canonical.normalize left) (Canonical.normalize right)

private def flag (fields : Object) (name : String) (wanted : Bool) : Option Unit := do
  let .bool actual ← field? fields name | none
  guard (actual = wanted)

private def support := ["formation", "checkpoint", "target"]

private def timeline (fields : Object) (key : String) : Option Nat :=
  field? fields key >>= natural? (2 ^ 63 - 1)

private def checkSupport (registration other : Object) : Option Unit :=
  support.forM fun key => do
    guard (same (← field? registration key) (← field? other key))

private def band? (unitBound : Bool) : Value → Option Band
  | .array [a, b] => do
    let lower ← rational? 14000 a
    let upper ← rational? 14000 b
    guard (0 ≤ lower ∧ lower ≤ upper ∧ (unitBound = true → upper ≤ 1))
    return ⟨lower, upper⟩
  | _ => none

private def qualifiedUnit (registration : Object) : Option Bool := do
  let target ← field? registration "target" >>= object? ["sample_id", "well_id", "lab_id", "source_family",
    "depth_datum", "depth_m", "method", "observable", "unit"]
  let _ ← field? target "depth_m" >>= band? false
  let .string observable ← field? target "observable" | none
  match observable with
  | "transformed-fraction" => named target "unit" "1" *> pure true
  | "vitrinite-reflectance-percent" => named target "unit" "%" *> pure false
  | _ => none

private def readReport (selected : Selected) (inputs : Originals) (review : Object) : Option Object := do
  named review "format" "scicert-reservoir-formation-regime-review/1"
  named review "case_id" "RESERVOIR_FORMATION"
  named review "regime_cell" "source_quality_and_thermal_maturation"
  named review "endpoint" "source_maturity"
  named review "selection_sha256" selected.selection
  named review "trust_snapshot_sha256" selected.trust
  named review "result_sha256" selected.resultDigest
  let candidate ← field? review "candidate" >>= object? ["source_digest", "build_digest", "registry_digest"]
  named candidate "source_digest" selected.sourceDigest
  named candidate "build_digest" selected.buildDigest
  named candidate "registry_digest" selected.registryDigest
  let roles ← field? review "original_roles" >>= object? ["proof_request", "registration", "thermal_request", "forecast", "assay"]
  named roles "proof_request" selected.proofRequest
  named roles "registration" inputs.registration.digest
  named roles "thermal_request" selected.thermalRequest
  named roles "forecast" inputs.forecast.digest
  named roles "assay" inputs.assay.digest
  flag review "registered_proof_source_matches" true
  flag review "formal_handoff_authenticated" false
  flag review "field_qualification_established" false
  let comparison ← field? review "comparison" >>= object? (support ++ ["format", "status", "decision",
    "registration_sha256", "forecast_sha256", "measurement_sha256", "measurement_interval", "maximum_absolute_error",
    "scenarios", "fit_forecast_replayed", "forecast_custody_authenticated", "observation_origin_authenticated",
    "field_qualification_established"])
  named comparison "format" "scicert-reservoir-r01-maturity-comparison/1"
  named comparison "status" "CONDITIONAL_MATURITY_COMPARISON"
  named comparison "registration_sha256" inputs.registration.digest
  named comparison "forecast_sha256" inputs.forecast.digest
  named comparison "measurement_sha256" inputs.assay.digest
  flag comparison "fit_forecast_replayed" true
  for field in ["forecast_custody_authenticated", "observation_origin_authenticated", "field_qualification_established"] do
    flag comparison field false
  return comparison

private def matchScenario (observed : Band) (limit : ℚ) (unitBound : Bool)
    (dated thermal : String) (forecast output : Value) : Option Scenario := do
  let item ← object? ["fit_decision", "prediction"] forecast
  let .string fit ← field? item "fit_decision" | none
  let prediction ← field? item "prediction"
  let rawBands ← array? (band? unitBound) prediction
  guard (rawBands.length ≤ 4096)
  let excluded := fit == "DISCONFIRMED" || fit == "NO_DATED_CHRONOLOGY"
  let row : Scenario := ⟨dated, thermal, rawBands, excluded⟩
  if excluded then
    guard rawBands.isEmpty
    let report ← object? ["fit_decision", "decision"] output
    named report "fit_decision" fit
    named report "decision" Verdict.excluded.text
  else
    guard (fit ∈ ["NO_MEASUREMENTS", "UNRESOLVED", "WITNESSED_COMPATIBLE"])
    let report ← object? ["fit_decision", "prediction", "decision", "absolute_error"] output
    named report "fit_decision" fit
    guard (same (← field? report "prediction") prediction)
    named report "decision" (row.decision observed limit).text
    let error ← field? report "absolute_error"
    match errorFor observed rawBands with
    | none => guard (same error .null)
    | some band => guard (band? false error = some band)
  return row

private def matchScenarios (forecast report : Object) (observed : Band) (limit : ℚ) (unitBound : Bool) :
    Option (List Scenario) := do
  let forecasts ← field? forecast "scenarios" >>= keyed?
  let reports ← field? report "scenarios" >>= object? (forecasts.map Prod.fst)
  guard (0 < forecasts.length ∧ forecasts.length ≤ 16)
  let rows ← forecasts.mapM fun (dated, data) => do
    let models ← keyed? data
    let cases ← field? reports dated >>= object? (models.map Prod.fst)
    guard (0 < models.length ∧ models.length ≤ 16)
    models.mapM fun (thermal, forecast) => do
      matchScenario observed limit unitBound dated thermal forecast (← field? cases thermal)
  return rows.flatten

/-- The digest measurements and availability of the selected assay are host
premises. The four measured documents supply the exact error calculation. -/
def replay (selected : Selected) (inputs : Originals) (limits : Limits) : Option Projection := do
  let pins := selected.pins ++ [selected.proofRequest, selected.thermalRequest, selected.selection, selected.trust,
    selected.sourceDigest, selected.buildDigest, selected.registryDigest, selected.resultDigest]
  guard (inputs.pins = selected.pins ∧ pins.Nodup ∧ pins.all Graph.digestSyntax = true)
  let registration ← decodeBytes (object? (support ++ ["format", "issued_at_s", "maximum_absolute_error",
    "thermal_request_sha256", "fit_originals", "fit_exposure"])) inputs.registration.bytes limits
  named registration "format" "scicert-reservoir-r01-maturity-registration/2"
  named registration "thermal_request_sha256" selected.thermalRequest
  let forecast ← decodeBytes (object? (support ++ ["format", "registration_sha256", "thermal_request_sha256",
    "issued_at_s", "scenarios"])) inputs.forecast.bytes limits
  named forecast "format" "scicert-reservoir-r01-fit-only-maturity-forecast/1"
  named forecast "registration_sha256" inputs.registration.digest
  named forecast "thermal_request_sha256" selected.thermalRequest
  let assay ← decodeBytes (object? (support ++ ["format", "registration_sha256", "acquired_at_s", "available_at_s",
    "interval"])) inputs.assay.bytes limits
  named assay "format" "scicert-reservoir-r01-maturity-field-measurement/1"
  named assay "registration_sha256" inputs.registration.digest
  let review ← decodeBytes (object? ["format", "status", "case_id", "regime_cell", "endpoint", "candidate",
    "trust_snapshot_sha256", "selection_sha256", "original_roles", "fit_original_sha256s", "protected_original_sha256s",
    "checker_source_sha256", "registered_proof_source_sha256", "registered_proof_source_matches", "comparison",
    "formal_handoff_authenticated", "field_qualification_established", "result_sha256"]) inputs.review.bytes limits
  let report ← readReport selected inputs review
  checkSupport registration forecast
  checkSupport registration assay
  checkSupport registration report
  let issued ← timeline registration "issued_at_s"
  let forecastAt ← timeline forecast "issued_at_s"
  let acquired ← timeline assay "acquired_at_s"
  let available ← timeline assay "available_at_s"
  guard (issued = forecastAt ∧ issued < acquired ∧ acquired ≤ available)
  let limitField ← field? registration "maximum_absolute_error"
  let limit ← rational? 4096 limitField
  guard (0 ≤ limit ∧ same limitField (← field? report "maximum_absolute_error") = true)
  let units ← qualifiedUnit registration
  let interval ← field? assay "interval"
  let observed ← band? units interval
  guard (same interval (← field? report "measurement_interval"))
  let scenarios ← matchScenarios forecast report observed limit units
  let projection : Projection := ⟨limit, observed, scenarios⟩
  named report "decision" projection.decision.text
  named review "status" (if projection.decision = .outside then "REJECTED" else "OPEN")
  return projection

#print axioms pointwise_bounds
#print axioms retained_error_sound
#print axioms score_within
#print axioms score_outside

end GeoLean.ReservoirFormation.R01.MaturityComparison
