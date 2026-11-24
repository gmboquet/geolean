import GeoLean.Validation.CoDatumFloodComparison
import GeoLean.Wire.Graph.EnvelopeTypes

/-! Retrospective comparison of one admitted censored environmental assay.
The host authenticates the releases, reference and original sample support.
The finite comparison preserves the closed quantification boundary. -/
namespace GeoLean.HAB.R02.CensoredFieldComparison

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open GeoLean.Validation.CoDatumFloodObservation (DepthRange discrepancyRange discrepancy_sound)
open Set

def closedError (reference assay : Band) : Band :=
  let bounds := discrepancyRange reference ⟨assay.1, some assay.2⟩
  (bounds.lower, bounds.upper.getD 0)

inductive ThresholdStatus where
  | below
  | atOrAbove
  | unresolved
  deriving DecidableEq, Repr

def thresholdStatus (band : Band) (threshold : ℚ) : ThresholdStatus :=
  if band.2 < threshold then .below
  else if threshold ≤ band.1 then .atOrAbove else .unresolved

inductive Decision where
  | within
  | outside
  | unresolved
  deriving DecidableEq, Repr

structure Endpoint where
  absoluteError : Band
  modelStatus : ThresholdStatus
  assayStatus : ThresholdStatus
  decision : Decision
  deriving DecidableEq

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure Documents where
  request : Original
  protocol : Original
  budgetSupport : Original
  reference : Original
  observation : Original
  result : Original

def Documents.pins (documents : Documents) : List String :=
  [documents.request.measuredDigest, documents.protocol.measuredDigest, documents.budgetSupport.measuredDigest,
    documents.reference.measuredDigest, documents.observation.measuredDigest, documents.result.measuredDigest]

structure Selected where
  pins : List String
  receiverId : String
  sampleSupport : String

structure Parsed where
  reference : Band
  assay : Band
  detection : ℚ
  quantification : ℚ
  threshold : ℚ
  tolerance : ℚ
  reported : Endpoint

def Parsed.expected (parsed : Parsed) : Endpoint :=
  let error := closedError parsed.reference parsed.assay
  ⟨error, thresholdStatus parsed.reference parsed.threshold, thresholdStatus parsed.assay parsed.threshold,
    if parsed.tolerance < error.1 then .outside else .unresolved⟩

private def at? (value : Value) (name : String) : Option Value :=
  match value with
  | .object fields => field? fields name
  | _ => none

private def same (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def text? : Value → Option String
  | .string s => some s
  | _ => none

private def digest? (value : Value) : Option String := do
  let digest ← text? value
  same (Graph.digestSyntax digest = true)
  return digest

private def matchField (first second : Value) (name : String) : Option Unit := do
  let expected ← at? first name
  let actual ← at? second name
  same (Canonical.normalize expected = Canonical.normalize actual)

private def band? (bits : Nat) (nonnegative : Bool) : Value → Option Band
  | .array [lo, hi] => do
    let lower ← rational? bits lo
    let upper ← rational? bits hi
    same (lower ≤ upper ∧ (nonnegative = false ∨ 0 ≤ lower))
    return (lower, upper)
  | _ => none

private def thresholdStatus? : Value → Option ThresholdStatus
  | .string "BELOW_THRESHOLD" => some .below
  | .string "AT_OR_ABOVE_THRESHOLD" => some .atOrAbove
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def decision? : Value → Option Decision
  | .string "WITHIN_TOLERANCE" => some .within
  | .string "OUTSIDE_TOLERANCE" => some .outside
  | .string "UNRESOLVED" => some .unresolved
  | _ => none

private def support := ["receiver_id", "time_epoch", "time_s", "sample_support"]
private def requestPins := ["budget_request_sha256", "budget_report_sha256", "protocol_sha256",
  "species_observation_sha256", "toxin_observation_sha256"]

private def decodeScope (selected : Selected) (documents : Documents) (limits : Limits) : Option Parsed := do
  let request ← decodeBytes some documents.request.bytes limits
  let protocol ← decodeBytes some documents.protocol.bytes limits
  let output ← decodeBytes some documents.budgetSupport.bytes limits
  let reference ← decodeBytes some documents.reference.bytes limits
  let observation ← decodeBytes some documents.observation.bytes limits
  let result ← decodeBytes some documents.result.bytes limits
  let _ ← object? ("format" :: requestPins) request
  at? request "format" >>= literal? "scicert-hab-endpoint-comparison-request/1"
  at? request "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  at? request "toxin_observation_sha256" >>= literal? documents.observation.measuredDigest
  let external ← ["budget_request_sha256", "budget_report_sha256", "species_observation_sha256"].mapM
    (fun key => at? request key >>= digest?)
  at? protocol "format" >>= literal? "scicert-hab-endpoint-protocol/1"
  at? protocol "receiver_id" >>= literal? selected.receiverId
  at? protocol "sample_support" >>= literal? selected.sampleSupport
  let analyte ← at? protocol "toxin_id" >>= text?
  let method ← at? protocol "toxin_method_sha256" >>= digest?
  let partition ← at? protocol "partition_sha256" >>= digest?
  let time ← at? protocol "time_s" >>= rational? 4096
  let threshold ← at? protocol "toxin_threshold_ug_l" >>= rational? 96
  let tolerance ← at? protocol "toxin_tolerance_ug_l" >>= rational? 96
  same (0 < threshold ∧ 0 ≤ tolerance)
  let _ ← object? ["format", "configuration_sha256", "receiver_input_sha256", "field_prediction_sha256", "segments"] output
  at? output "format" >>= literal? "scicert-hab-receiving-budget-output/2"
  at? output "field_prediction_sha256" >>= literal? documents.reference.measuredDigest
  let configuration ← at? output "configuration_sha256" >>= digest?
  let receiverInput ← at? output "receiver_input_sha256" >>= digest?
  let .array windows ← at? output "segments" | none
  let ranges ← windows.mapM (fun segment => at? segment "window_s" >>= band? 4096 false)
  same (0 < ranges.length ∧ ranges.length ≤ 128 ∧
    ranges.all (fun band => decide (band.1 < band.2)) = true ∧
    ranges.any (fun band => decide (band.1 ≤ time ∧ time ≤ band.2)) = true)
  at? reference "format" >>= literal? "scicert-hab-endpoint-prediction/1"
  at? reference "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  at? reference "configuration_sha256" >>= literal? configuration
  at? reference "receiver_input_sha256" >>= literal? receiverInput
  let _ ← (support ++ ["toxin_id"]).mapM (matchField protocol reference)
  let model ← at? reference "toxin_concentration_ug_l" >>= band? 96 true
  let _ ← object? (["format", "protocol_sha256", "analyte_id", "method_sha256", "assay_kind", "unit",
    "lower_detection_limit", "lower_quantification_limit", "censoring", "observed_band", "collected_at",
    "available_at", "raw_source_sha256"] ++ support) observation
  at? observation "format" >>= literal? "scicert-hab-toxin-observation/1"
  at? observation "protocol_sha256" >>= literal? documents.protocol.measuredDigest
  at? observation "analyte_id" >>= literal? analyte
  at? observation "method_sha256" >>= literal? method
  at? observation "assay_kind" >>= literal? "toxin_assay"
  at? observation "unit" >>= literal? "ug/L"
  at? observation "censoring" >>= literal? "detected_below_quantification"
  let _ ← support.mapM (matchField protocol observation)
  let .integer collected ← at? observation "collected_at" | none
  let .integer available ← at? observation "available_at" | none
  same (0 ≤ collected ∧ collected ≤ available)
  let rawSource ← at? observation "raw_source_sha256" >>= digest?
  same ((documents.pins ++ external ++ [method, partition, rawSource, configuration, receiverInput]).Nodup)
  let assay ← at? observation "observed_band" >>= band? 96 true
  let lod ← at? observation "lower_detection_limit" >>= rational? 96
  let loq ← at? observation "lower_quantification_limit" >>= rational? 96
  at? result "format" >>= literal? "scicert-hab-endpoint-comparison-result/1"
  at? result "link_id" >>= literal? "L-RIVER-NUTRIENT-HAB"
  at? result "request_sha256" >>= literal? documents.request.measuredDigest
  let original ← at? result "originals"
  let _ ← requestPins.mapM (matchField request original)
  at? original "output_sha256" >>= literal? documents.budgetSupport.measuredDigest
  at? original "field_prediction_sha256" >>= literal? documents.reference.measuredDigest
  at? original "configuration_sha256" >>= literal? configuration
  at? original "receiver_input_sha256" >>= literal? receiverInput
  at? original "toxin_method_sha256" >>= literal? method
  at? original "toxin_raw_source_sha256" >>= literal? rawSource
  at? original "partition_sha256" >>= literal? partition
  let resultScope ← at? result "scope"
  let _ ← object? support resultScope
  let _ ← support.mapM (matchField protocol resultScope)
  let endpoint ← at? result "endpoints" >>= fun revisions => at? revisions "toxin"
  let _ ← ["analyte_id", "assay_kind", "unit", "censoring", "lower_detection_limit", "lower_quantification_limit",
    "collected_at", "available_at"].mapM (matchField observation endpoint)
  same (at? endpoint "assay_band" = at? observation "observed_band" ∧
    at? endpoint "model_band" = at? reference "toxin_concentration_ug_l" ∧
    at? endpoint "threshold" = at? protocol "toxin_threshold_ug_l" ∧
    at? endpoint "tolerance" = at? protocol "toxin_tolerance_ug_l" ∧
    at? endpoint "threshold_conflict" = some (.bool false))
  let decision ← at? endpoint "decision" >>= decision?
  let status ← at? result "status" >>= text?
  let budgetStatus ← at? result "budget_status" >>= text?
  same (status ∈ ["OPEN", "REJECTED"] ∧ budgetStatus ∈ ["OPEN", "REJECTED"] ∧
    ((decision = .outside ∨ budgetStatus = "REJECTED") → status = "REJECTED"))
  let compared : Endpoint := ⟨← at? endpoint "absolute_error_enclosure" >>= band? 4096 true,
    ← at? endpoint "model_threshold_status" >>= thresholdStatus?,
    ← at? endpoint "assay_threshold_status" >>= thresholdStatus?, decision⟩
  return ⟨model, assay, lod, loq, threshold, tolerance, compared⟩

structure Checked (selected : Selected) (documents : Documents) (limits : Limits) where
  parsed : Parsed
  originals_exact : documents.pins = selected.pins
  scope_exact : decodeScope selected documents limits = some parsed
  censoring_exact : parsed.assay = (parsed.detection, parsed.quantification) ∧
    0 ≤ parsed.detection ∧ parsed.detection < parsed.quantification ∧ parsed.threshold = parsed.quantification
  comparison_exact : parsed.reported = parsed.expected

inductive Failure where
  | originalMismatch
  | scopeRejected
  | censoringMismatch
  | comparisonMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (documents : Documents) (limits : Limits) :
    Except Failure (Checked selected documents limits) :=
  if original : documents.pins = selected.pins then
    if selected.pins.Nodup ∧ selected.pins.all Graph.digestSyntax = true then
      match decoded : decodeScope selected documents limits with
      | none => .error .scopeRejected
      | some parsed =>
        if censoring : parsed.assay = (parsed.detection, parsed.quantification) ∧
            0 ≤ parsed.detection ∧ parsed.detection < parsed.quantification ∧ parsed.threshold = parsed.quantification then
          if compared : parsed.reported = parsed.expected then
            .ok ⟨parsed, original, decoded, censoring, compared⟩
          else .error .comparisonMismatch
        else .error .censoringMismatch
    else .error .originalMismatch
  else .error .originalMismatch

/-- The closed upper quantification limit and a strictly smaller admitted
measurement both remain compatible with the original censoring report. -/
theorem Checked.thresholdAmbiguous {selected documents limits} (checked : Checked selected documents limits) :
    ∃ below atLimit : ℝ, below ∈ realBand checked.parsed.assay ∧ atLimit ∈ realBand checked.parsed.assay ∧
      below < (checked.parsed.threshold : ℝ) ∧ (checked.parsed.threshold : ℝ) ≤ atLimit := by
  obtain ⟨assay, _, width, limit⟩ := checked.censoring_exact
  rw [assay, limit]
  have strict : (checked.parsed.detection : ℝ) < checked.parsed.quantification := by exact_mod_cast width
  exact ⟨checked.parsed.detection, checked.parsed.quantification, ⟨le_rfl, strict.le⟩,
    ⟨strict.le, le_rfl⟩, strict, le_rfl⟩

/-- The checked discrepancy covers any simultaneously admitted reference
and environmental observation values on the selected support. -/
theorem Checked.discrepancyEnclosed {selected documents limits} (checked : Checked selected documents limits)
    {model measured : ℝ} (reference : model ∈ realBand checked.parsed.reference)
    (assay : measured ∈ realBand checked.parsed.assay) :
    |measured - model| ∈ realBand checked.parsed.reported.absoluteError := by
  rw [checked.comparison_exact]
  let exactAssay : DepthRange := ⟨checked.parsed.assay.1, some checked.parsed.assay.2⟩
  have observationBound : exactAssay.Contains measured := by
    refine ⟨assay.1, ?_⟩
    intro endpoint same
    have equal := Option.some.inj same
    simpa only [← equal] using assay.2
  have covered := discrepancy_sound checked.parsed.reference exactAssay reference observationBound
  exact ⟨covered.1, covered.2 _ rfl⟩

#print axioms Checked.thresholdAmbiguous
#print axioms Checked.discrepancyEnclosed
end GeoLean.HAB.R02.CensoredFieldComparison
