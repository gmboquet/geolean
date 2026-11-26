import GeoLean.Validation.PromiceHeldOut

open GeoLean.Validation.PromiceHeldOut

namespace GeoLean.PromiceStationOriginalsFixture

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private def bytes (text : String) : List UInt8 :=
  text.toList.map (fun c => UInt8.ofNat c.toNat)

-- Artificial inputs exercise the registered wire and arithmetic without field observations.
private def execution := bytes r#"{
  "identity":{"digest":"synthetic-protocol"},
  "real_control":{"control_id":"promice-cen-dy2-2020-v40.1/1","expected_outcome":"REJECTED",
    "dataset_persistent_id":"synthetic-station","dataset_version":"fixture",
    "expected_held_out_observations":2,"expected_held_out_agreements":0},
  "targets":{"real_negative_control":{"positive_credit":false,"expected_decision":"REJECTED",
    "measurement_allowance":"0/1","structural_discrepancy_allowance":"0/1","observation_tolerance":"0/1"}}
}"#

private def candidate := bytes r#"{
  "observations":[
    {"id":"winter","partition":"validation","origin":"real","qoi":"temperature","unit":"degrees_C",
      "source_digest":"synthetic-station-file","source_locator":{"row_key":"2020-01-01","row_key_column":"time","column":"t_u"},
      "value":"-8/1","scale":"40/1","offset":"-30/1","tolerance":"0/1","measurement_uncertainty":"0/1",
      "structural_discrepancy":{"bound":"0/1"},"coordinate":["0/1","0/1","0/1","0/1"]},
    {"id":"summer","partition":"validation","origin":"real","qoi":"temperature","unit":"degrees_C",
      "source_digest":"synthetic-station-file","source_locator":{"row_key":"2020-07-01","row_key_column":"time","column":"t_u"},
      "value":"-18/1","scale":"40/1","offset":"-30/1","tolerance":"0/1","measurement_uncertainty":"0/1",
      "structural_discrepancy":{"bound":"0/1"},"coordinate":["0/1","0/1","0/1","0/1"]}],
  "uq":{"scenarios":[{"weight":"1/1","error_bounds":{"distribution":{"bound":"0/1"},"sampling":{"bound":"0/1"},
    "discretization":{"bound":"0/1"},"solver":{"bound":"0/1"},"surrogate":{"bound":"0/1"},"numerical":{"bound":"0/1"}},
    "candidate":{"fields":{"temperature":{"terms":[{"coefficient":"1/2","powers":[0,0,0,0]}]}}}}]}
}"#

private def manifest := bytes r#"{
  "dataset":{"persistent_id":"synthetic-station","version":"fixture"},
  "selection":{"unit":"degrees_C","calibration_station":"CEN","validation_station":"DY2",
    "observation_operator":"degrees_C = 40 * normalized_temperature - 30","variable":"t_u",
    "dates":["2020-01-01","2020-07-01"]},
  "sources":[{"filename":"DY2_month.csv","digest":"synthetic-station-file","format":"csv","role":"observations"}]
}"#

private def report := bytes r#"{
  "control_id":"promice-cen-dy2-2020-v40.1/1","protocol_digest":"synthetic-protocol",
  "outcome":{"real_verification_passed":false,"status":"REJECTED","held_out_observation_count":2,
    "held_out_agreement_count":0,"predictions":[
    {"id":"winter","partition":"validation","agreement":false,"scenario_predictions":["-10/1"],
      "observed_value":"-8/1","predictive_mean":"-10/1","absolute_discrepancy":"2/1","total_allowance":"0/1"},
    {"id":"summer","partition":"validation","agreement":false,"scenario_predictions":["-10/1"],
      "observed_value":"-18/1","predictive_mean":"-10/1","absolute_discrepancy":"8/1","total_allowance":"0/1"}]}
}"#

private def frame := "time,t_u,note\n2020-01-01,-8.0,first\n2020-07-01,-18.0,last"

theorem originalStation :
    stationFromBytes? (bytes (frame ++ "\n")) =
      some ("time,t_u,note", [("2020-01-01", "-8.0,first"), ("2020-07-01", "-18.0,last")]) := by
  decide +kernel

theorem originalDisagreements :
    replayFromOriginals? execution candidate manifest (bytes (frame ++ "\n")) report {} =
      some [("winter", 2), ("summer", 8)] := by
  decide +kernel

theorem changedObservation :
    replayFromOriginals? execution candidate manifest
      (bytes "time,t_u,note\n2020-01-01,-9.0,first\n2020-07-01,-18.0,last\n") report {} = none := by
  decide +kernel

theorem duplicateObservation :
    replayFromOriginals? execution candidate manifest
      (bytes (frame ++ "\n2020-01-01,-8.0,again\n")) report {} = none := by
  decide +kernel

theorem missingFinalNewline : stationFromBytes? (bytes frame) = none := by
  decide +kernel

theorem unregisteredQuote : stationFromBytes? (bytes "time,t_u\n2020-01-01,\"-8.0\"\n") = none := by
  decide +kernel

private def scopePins : W52PromicePins where
  manifestDigest := "synthetic-manifest"
  protocolDigest := "synthetic-protocol"
  ensembleDigest := "synthetic-ensemble"
  inventoryDigest := "synthetic-inventory"
  candidateDigest := "synthetic-candidate"
  retainedReplayDigest := "synthetic-replay"

private def originalSource (caseId regime manifestDigest : String) :=
  bytes (r#"{"format":"scicert-w52-pilot-demonstration-source/0.1",
    "protocol_version":"w52-w46-original-byte-real-demonstration/v2",
    "inventory_sha256":"synthetic-inventory","candidate_sha256":"synthetic-candidate",
    "retained_replay_sha256":"synthetic-replay","case_id":""# ++ caseId ++
    r#"","regime_cell":""# ++ regime ++ r#"","source_manifest_sha256":""# ++ manifestDigest ++ "\"}")

private def criterion := bytes (r#"{"format":"scicert-promice-observation-control-request/1",
  "manifest":{"sha256":"synthetic-manifest","bytes":"# ++ toString manifest.length ++
  r#"},"protocol_sha256":"synthetic-protocol","ensemble_sha256":"synthetic-ensemble",
  "allowances":{"interpretation":"negative-control-zero-extra/v1","unit":"delta_degrees_C",
    "measurement_uncertainty":"0/1","structural_discrepancy":"0/1","tolerance":"0/1"}}"#)

private def replayScoped (source : List UInt8) :=
  replayW52Promice? scopePins source criterion execution candidate manifest (bytes (frame ++ "\n")) report {}

theorem registeredScopeRetainsDisagreements :
    replayScoped (originalSource "FLOODING" "pluvial_fluvial_and_groundwater" "synthetic-manifest") =
      some [("winter", 2), ("summer", 8)] := by
  decide +kernel

theorem anotherFloodingRegimeRefused :
    replayScoped (originalSource "FLOODING" "urban_coastal_and_compound_boundaries" "synthetic-manifest") = none := by
  decide +kernel

theorem anotherCaseRefused :
    replayScoped (originalSource "CARBON" "land_soil_vegetation_and_disturbance" "synthetic-manifest") = none := by
  decide +kernel

theorem registeredScopeRejectsForeignManifest :
    replayScoped (originalSource "FLOODING" "pluvial_fluvial_and_groundwater" "foreign-manifest") = none := by
  decide +kernel

#print axioms originalStation
#print axioms originalDisagreements
#print axioms changedObservation
#print axioms duplicateObservation
#print axioms missingFinalNewline
#print axioms unregisteredQuote
#print axioms registeredScopeRetainsDisagreements
#print axioms anotherFloodingRegimeRefused
#print axioms anotherCaseRefused
#print axioms registeredScopeRejectsForeignManifest

end GeoLean.PromiceStationOriginalsFixture
