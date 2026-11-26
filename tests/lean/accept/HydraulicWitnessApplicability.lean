import GeoLean.Foundation.HydraulicWitnessApplicability

namespace GeoLean.HydraulicWitnessApplicabilityFixture

open GeoLean.Foundation.HydraulicWitnessApplicability

private def raw (text : String) : List UInt8 := text.toUTF8.data.toList

private def selected : Selection where
  protocol := "sha256:eb9311d90839d66e6dac6560d2fc49e635064e1875de1dae3fa1c7d17e97105d"
  endpoint := "sha256:811ba463fefb1f36f7abce3771b7fdba7ad217cecb4af92926a72f2fbcdb909e"
  observation := "sha256:7e6e5f565f1545fe1e0f089f909d679de021310fd7ab1e2cd02c72abefa7af2e"
  witness := "sha256:eedd314dac6edceb55a2bfc7987a55877cb754e10d80a41af5c39639b4a9d948"
  producer := ⟨"synthetic-hydraulic-producer", "fixture:wet_dry",
    "sha256:5ea69c71f3bf48ac21e3aad86eeb3a2eb5df31610a1bfb4ef6c4a4b42a2f2dca",
    "sha256:68a1a437b4f791c1aa1e63ba27d50883ccad34aeddd9caa4e23a1584c34d8e39"⟩
  observer := "synthetic-independent-observer"
  implementation := "sha256:567a2925281147a05f227aff11ac7fb444a7d28147b62865ad63fcc9ef996713"
  workloadInput := "sha256:f75430b8a630c17c09885511e116ffa09831a61b9714f1954995b93c4c076805"
  workloadBytes := 184

private def originals : Originals := ⟨
  ⟨raw (include_str "../../fixtures/hydraulic_witness_applicability/registered.json"),
    "sha256:eb9311d90839d66e6dac6560d2fc49e635064e1875de1dae3fa1c7d17e97105d"⟩,
  ⟨raw (include_str "../../fixtures/hydraulic_witness_applicability/endpoint.json"),
    "sha256:811ba463fefb1f36f7abce3771b7fdba7ad217cecb4af92926a72f2fbcdb909e"⟩,
  ⟨raw (include_str "../../fixtures/hydraulic_witness_applicability/observer.json"),
    "sha256:7e6e5f565f1545fe1e0f089f909d679de021310fd7ab1e2cd02c72abefa7af2e"⟩,
  ⟨raw (include_str "../../fixtures/hydraulic_witness_applicability/witness-v2.json"),
    "sha256:eedd314dac6edceb55a2bfc7987a55877cb754e10d80a41af5c39639b4a9d948"⟩⟩

private inductive Outcome where
  | applicable (frame datum : String) (readStart readFinish : Nat)
  | refused (failure : Failure)
  deriving DecidableEq

private def received : Outcome :=
  match check selected originals {bytes := 16384, depth := 16, nodes := 4096, stringChars := 512} with
  | .ok applied => .applicable applied.witness.val.scope.frame applied.witness.val.scope.verticalDatum
      applied.observation.val.readStarted applied.observation.val.readFinished
  | .error failure => .refused failure

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem accepts_exact_registered_witness :
    received = .applicable "synthetic-meter-grid" "synthetic-vertical-datum" 102 103 := by
  decide +kernel

private def preparedRequestPin :=
  "sha256:1111111111111111111111111111111111111111111111111111111111111111"

private def preparedRequest (baseline : Option String) (registered : Nat) (datum : String) : Original :=
  let baselineField := baseline.elim "" (fun pin => "\"baseline_protocol_sha256\":\"" ++ pin ++ "\",")
  ⟨raw (r#"{"format":"scicert-formal-proof-request/1","task_id":"PROOF-REQUEST-PILOT-FLOODING-R03",
    "phase":"prepare","status":"PREPARED_SOURCE_SCOPE","case_id":"FLOODING",
    "regime_cell":"wet_dry_shocks_structures_and_sediment","owner":"PP02 with method owners",
    "registered_at":"# ++ toString registered ++ "," ++ baselineField ++ r#"
    "formal_contract_sha256":"sha256:2222222222222222222222222222222222222222222222222222222222222222",
    "pilot_contract_sha256":"sha256:3333333333333333333333333333333333333333333333333333333333333333",
    "charter_sha256":"sha256:4444444444444444444444444444444444444444444444444444444444444444",
    "registered_model":{
      "model_sha256":"sha256:cf867f3f37f28235d9427417b6db66b494c29277c8018cfae0a64489458aafc4",
      "mesh_sha256":"sha256:7cd298f9863bf2503d7a429790f87ce80cefffd9c557b7c91d2c8610fd73fa9f",
      "equations_sha256":"sha256:5555555555555555555555555555555555555555555555555555555555555555",
      "target_map_sha256":"sha256:6666666666666666666666666666666666666666666666666666666666666666",
      "scope":{"frame":"synthetic-meter-grid","time_epoch":"synthetic-event-relative",
        "window_s":["0/1","10/1"],"vertical_datum":""# ++ datum ++ r#""}},
    "formal_obligations":{
      "endpoint":{"status":"OPEN","original_roles":["model_sha256","equations_sha256","target_map_sha256","mesh_sha256"]},
      "field_comparison":{"status":"OPEN","original_roles":["target_map_sha256","mesh_sha256"]},
      "survey_projection":{"status":"OPEN","original_roles":["target_map_sha256","mesh_sha256"]},
      "numerical_reference":{"status":"OPEN","original_roles":["model_sha256","equations_sha256","target_map_sha256","mesh_sha256"]},
      "temporal_comparison":{"status":"OPEN","original_roles":["target_map_sha256","mesh_sha256"]},
      "changed_input":{"status":"OPEN","original_roles":["model_sha256","equations_sha256","target_map_sha256","mesh_sha256"]}}
  }"#), preparedRequestPin⟩

private def preparedBound (baseline : Option String) (registered : Nat) (datum : String) : Bool :=
  (bindR03PreparedBaseline? preparedRequestPin (preparedRequest baseline registered datum) originals.protocol
    {bytes := 16384, depth := 16, nodes := 4096, stringChars := 512}).isSome

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem prepared_request_binds_exact_baseline :
    preparedBound (some selected.protocol) 100 "synthetic-vertical-datum" = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem prepared_request_refuses_unbound_baseline_or_context :
    preparedBound none 100 "synthetic-vertical-datum" = false ∧
    preparedBound (some selected.endpoint) 100 "synthetic-vertical-datum" = false ∧
    preparedBound (some selected.protocol) 101 "synthetic-vertical-datum" = false ∧
    preparedBound (some selected.protocol) 100 "foreign-datum" = false := by
  decide +kernel

#print axioms accepts_exact_registered_witness
#print axioms prepared_request_binds_exact_baseline
#print axioms prepared_request_refuses_unbound_baseline_or_context

end GeoLean.HydraulicWitnessApplicabilityFixture
