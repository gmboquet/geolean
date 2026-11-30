import GeoLean.Coupling.SourceReservoirWellForecast

/-! Reconstruct a prospectively selected calibrated release from pinned originals.
The release clock and authorization pins are supplied by the caller. This module
checks correspondence and arithmetic, with issuer authentication as a host premise. -/
namespace GeoLean.Coupling.SourceReservoirWellRelease

open GeoLean.Wire
open SourceReservoirWellForecast
open TimeGeologyReceiverInput (Original)

structure ReleaseClock where
  protocolAttestation : String
  forecastAttestation : String
  releaseAttestation : String
  protocolAt : Nat
  forecastAt : Nat
  releaseAt : Nat

structure Originals where
  well : Original
  method : Original
  partition : Original
  calibrations : Quantities Original
  release : Original
  observation : Original
  worksheet : Original
  review : Original

private def prefixName := "scicert-source-reservoir-"
private def scopeNames := ["formation", "well_id", "frame", "section", "readout", "target_reference_id"]
private def bindings := ["request_sha256", "well_protocol_sha256", "measurement_method_sha256", "source_partition_sha256"]
private def instrumentFields := ["instrument_id", "raw_unit", "output_unit"]

private def naturals := Fields.natural? (2^63 - 1)
private def number := Fields.rational? 96

private def namedFormat (row : Object) (name : String) : Option Unit := named row "format" (prefixName ++ name)

private def same (first second : Value) : Bool :=
  Canonical.valueEq (Canonical.normalize first) (Canonical.normalize second)

private def values (row : Object) (names : List String) : Option Value := do
  let selected ← names.mapM fun name => do
    return (name, ← Fields.field? row name)
  return .object selected

private def checkScope (row : Object) (scope : Value) : Option Unit := do
  guard (same (← Fields.field? row "scope") scope)

private def checkBindings (row : Object) (charge : SourceReservoirOriginalCharge.Originals)
    (sources : Originals) : Option Unit := do
  named row "request_sha256" charge.transfer.pin
  named row "well_protocol_sha256" sources.well.pin
  named row "measurement_method_sha256" sources.method.pin
  named row "source_partition_sha256" sources.partition.pin

private def checkClock (row : Object) (clock : ReleaseClock) : Option Unit := do
  guard (clock.protocolAt < clock.forecastAt ∧ clock.forecastAt < clock.releaseAt)
  for (name, pin, instant) in [
      ("protocol", clock.protocolAttestation, clock.protocolAt),
      ("forecast", clock.forecastAttestation, clock.forecastAt),
      ("release", clock.releaseAttestation, clock.releaseAt)] do
    named row (name ++ "_attestation_sha256") pin
    let observed ← Fields.field? row (name ++ "_attested_at") >>= naturals
    guard (observed = instant)

private def reconstruction (scope : Value) (quantity : String) (spec : Value)
    (calibration : Original) (collected : Nat) (reading : Value) : Option Band := do
  let method ← Fields.object? ("calibration_sha256" :: instrumentFields) spec
  named method "calibration_sha256" calibration.pin
  named method "output_unit" (if quantity = "burial_m" then "m" else "kg-C")
  let data ← Fields.object? (["format", "scope", "quantity", "valid_from", "valid_until", "input_range",
    "scale", "offset", "absolute_radius"] ++ instrumentFields) calibration.value
  namedFormat data "well-calibration/1"
  named data "quantity" quantity
  checkScope data scope
  for key in instrumentFields do
    named data key (← field method key)
  let first ← Fields.field? data "valid_from" >>= naturals
  let last ← Fields.field? data "valid_until" >>= naturals
  guard (first ≤ collected ∧ collected ≤ last)
  let calibratedRange ← Fields.field? data "input_range" >>= band? 96
  let reading ← Fields.object? ["instrument_id", "unit", "value"] reading
  named reading "instrument_id" (← field method "instrument_id")
  named reading "unit" (← field method "raw_unit")
  let original ← Fields.field? reading "value" >>= number
  guard (calibratedRange.lower ≤ original ∧ original ≤ calibratedRange.upper)
  let scale ← Fields.field? data "scale" >>= number
  let offset ← Fields.field? data "offset" >>= number
  let radius ← Fields.field? data "absolute_radius" >>= number
  guard (scale ≠ 0 ∧ 0 ≤ radius)
  let center := scale * original + offset
  return ⟨center - radius, center + radius⟩

private def checkReconstruction (scope : Value) (protocol : Object) (sources : Originals)
    (charge : SourceReservoirOriginalCharge.Originals) (clock : ReleaseClock)
    (review : Object) : Option (Quantities Band) := do
  named protocol "measurement_method_sha256" sources.method.pin
  named protocol "source_partition_sha256" sources.partition.pin
  let method ← Fields.object? ["format", "scope", "channels"] sources.method.value
  namedFormat method "well-method/1"
  checkScope method scope
  let specs ← Fields.field? method "channels" >>= (eachQuantity · (fun _ spec => some spec))
  let partition ← Fields.object? ["format", "scope", "holdout_episode_id", "fitting_episode_ids"]
    sources.partition.value
  namedFormat partition "well-partition/1"
  checkScope partition scope
  let holdout ← field partition "holdout_episode_id"
  let fitted ← Fields.field? partition "fitting_episode_ids" >>= Fields.array? text?
  guard (fitted.Nodup ∧ holdout ∉ fitted)
  let worksheet ← Fields.object? (["format", "scope", "episode_id", "collected_at", "readings"] ++ bindings)
    sources.worksheet.value
  namedFormat worksheet "well-worksheet/1"
  checkScope worksheet scope
  checkBindings worksheet charge sources
  named worksheet "episode_id" holdout
  let collected ← Fields.field? worksheet "collected_at" >>= naturals
  guard (clock.forecastAt < collected ∧ collected ≤ clock.releaseAt)
  let readings ← Fields.field? worksheet "readings" >>= (eachQuantity · (fun _ reading => some reading))
  let bands : Quantities Band := ⟨
    ← reconstruction scope "burial_m" specs.burial sources.calibrations.burial collected readings.burial,
    ← reconstruction scope "oil_kg_c" specs.oil sources.calibrations.oil collected readings.oil,
    ← reconstruction scope "gas_kg_c" specs.gas sources.calibrations.gas collected readings.gas⟩
  let receipt ← Fields.field? review "worksheet_reconstruction" >>= object?
  namedFormat receipt "well-worksheet-reconstruction/1"
  checkScope receipt scope
  checkBindings receipt charge sources
  named receipt "worksheet_sha256" sources.worksheet.pin
  named receipt "observation_sha256" sources.observation.pin
  named receipt "episode_id" holdout
  guard ((← Fields.field? receipt "collected_at" >>= naturals) = collected)
  let pins ← Fields.field? receipt "calibration_sha256s" >>= (eachQuantity · (fun _ => text?))
  guard (pins = ⟨sources.calibrations.burial.pin, sources.calibrations.oil.pin, sources.calibrations.gas.pin⟩)
  let reported ← Fields.field? receipt "measurements" >>= (eachQuantity · (fun _ => band? 96))
  guard (reported = bands)
  return bands

private def forwardedScore (_ : String) (value : Value) : Option Score := do
  let row ← Fields.object? ["predicted_intervals", "observed_band", "absolute_error_enclosure",
    "tolerance", "decision"] value
  let predicted ← Fields.field? row "predicted_intervals" >>= Fields.array? (band? 16384)
  let observed ← Fields.field? row "observed_band" >>= band? 96
  let error ← Fields.field? row "absolute_error_enclosure" >>= fun raw => match raw with
    | .null => some none
    | _ => some <$> band? 16384 raw
  let tolerance ← Fields.field? row "tolerance" >>= number
  return ⟨predicted, observed, error, tolerance, ← field row "decision"⟩

private def matchReadout (protocol result well : Object) : Option Unit := do
  for key in ["formation", "frame", "section", "readout"] do
    named well key (← field protocol key)
  guard (same (← Fields.field? well "target_reference_id") (← Fields.field? result "target_reference_id"))
  let readout ← field well "readout"
  if readout = "modern" then
    let _ ← field well "target_reference_id"
  else
    guard (readout = "geological" ∧ same (← Fields.field? well "target_reference_id") .null)

/-- Link the prospective scope, selection, independent observation and calibrated
worksheet to the reconstructed baseline and report the exact per-quantity scores. -/
def replay (charge : SourceReservoirOriginalCharge.Originals) (clock : ReleaseClock)
    (sources : Originals) : Option (Quantities Score) := do
  let selected := [charge.transfer.pin, charge.protocol.pin, charge.geology.pin, charge.registration.pin,
    charge.result.pin, sources.well.pin, sources.method.pin, sources.partition.pin, sources.release.pin,
    sources.observation.pin, sources.worksheet.pin, sources.review.pin, sources.calibrations.burial.pin,
    sources.calibrations.oil.pin, sources.calibrations.gas.pin, clock.protocolAttestation,
    clock.forecastAttestation, clock.releaseAttestation]
  guard selected.Nodup
  let baseline ← (← SourceReservoirWellForecast.replay charge).lookup "baseline"
  let protocol ← object? charge.protocol.value
  let finite ← object? charge.result.value
  named protocol "well_protocol_sha256" sources.well.pin
  named finite "well_protocol_sha256" sources.well.pin
  let well ← Fields.object? (["format", "domain_reviewer", "forecast_reviewer", "well_custodian",
    "measurement_method_sha256", "source_partition_sha256", "tolerances"] ++ scopeNames) sources.well.value
  namedFormat well "well-protocol/2"
  let _ ← field well "well_id"
  let issuers ← ["domain_reviewer", "forecast_reviewer", "well_custodian"].mapM (field well)
  guard issuers.Nodup
  matchReadout protocol finite well
  let scope ← values well scopeNames
  let release ← Fields.object? ["format", "request_sha256", "well_protocol_sha256", "forecast_attestation_sha256",
    "observation_sha256", "worksheet_sha256"] sources.release.value
  namedFormat release "well-release/1"
  named release "request_sha256" charge.transfer.pin
  named release "well_protocol_sha256" sources.well.pin
  named release "forecast_attestation_sha256" clock.forecastAttestation
  named release "observation_sha256" sources.observation.pin
  named release "worksheet_sha256" sources.worksheet.pin
  let review ← object? sources.review.value
  namedFormat review "well-review/2"
  named review "link_id" "L-SOURCE-TO-RESERVOIR"
  named review "finite_report_sha256" charge.result.pin
  guard (same (← Fields.field? review "finite_report") charge.result.value)
  named review "protocol_sha256" charge.protocol.pin
  named review "time_geology_sha256" charge.geology.pin
  named review "receiver_registration_sha256" charge.registration.pin
  named review "release_sha256" sources.release.pin
  named review "observation_sha256" sources.observation.pin
  named review "worksheet_sha256" sources.worksheet.pin
  checkBindings review charge sources
  checkClock review clock
  guard (same (← values review scopeNames) scope)
  let observation ← Fields.object? (["format", "request_sha256", "well_protocol_sha256", "measurements"] ++ scopeNames)
    sources.observation.value
  namedFormat observation "independent-well-observation/1"
  named observation "request_sha256" charge.transfer.pin
  named observation "well_protocol_sha256" sources.well.pin
  guard (same (← values observation scopeNames) scope)
  let measured ← Fields.field? observation "measurements" >>= (eachQuantity · (fun _ => band? 96))
  let reconstructed ← checkReconstruction scope well sources charge clock review
  guard (measured = reconstructed)
  let tolerances ← Fields.field? well "tolerances" >>= (eachQuantity · (fun _ => number))
  guard (0 ≤ tolerances.burial ∧ 0 ≤ tolerances.oil ∧ 0 ≤ tolerances.gas)
  let expected : Quantities Score := ⟨score baseline.burial measured.burial tolerances.burial,
    score baseline.oil measured.oil tolerances.oil, score baseline.gas measured.gas tolerances.gas⟩
  let reported ← Fields.field? review "endpoints" >>= (eachQuantity · forwardedScore)
  guard (expected = reported)
  let finiteStatus ← field finite "status"
  guard (finiteStatus = "OPEN" ∨ finiteStatus = "REJECTED")
  let rejected := finiteStatus == "REJECTED" ||
    [expected.burial, expected.oil, expected.gas].any (fun entry => entry.decision == "OUTSIDE_TOLERANCE")
  named review "status" (if rejected then "REJECTED" else "OPEN")
  return expected

end GeoLean.Coupling.SourceReservoirWellRelease
