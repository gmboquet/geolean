import GeoLean.Flooding.R04.AdoptedRiskPower

namespace GeoLean.Flooding.R04.AdoptedRiskPowerFixture

open GeoLean.Flooding.R04.AdoptedRiskPower

-- Synthetic original bytes with externally measured pins.
private def original (pin text : String) : Original := ⟨text.toUTF8.data.toList, pin⟩

private def charter : Original :=
  original "sha256:0496ae413bd7715ef5ade15432e9be31166f8f4b58cb7abb4b5699a65fc9f282"
    r#"{"case_profile_version_and_owner":{"case_id":"FLOODING"},"quantitative_error_risk_usefulness_and_power_thresholds":{"cells":[{"regime_cell":"fluvial_control","risk_and_power":{"maximum_risk":"1/2","minimum_power":"1/2"}},{"regime_cell":"extreme_and_no_flood_events","risk_and_power":{"maximum_risk":"1/20","minimum_power":"4/5"}}]}}"#

private def duplicateCharter : Original :=
  original "sha256:32d8dd06ed420a0bf5dacae51eb320e517042c36e9062029cc2d90d9f4ab0e97"
    r#"{"case_profile_version_and_owner":{"case_id":"FLOODING"},"quantitative_error_risk_usefulness_and_power_thresholds":{"cells":[{"regime_cell":"extreme_and_no_flood_events","risk_and_power":{"maximum_risk":"1/20","minimum_power":"4/5"}},{"regime_cell":"extreme_and_no_flood_events","risk_and_power":{"maximum_risk":"1/20","minimum_power":"4/5"}}]}}"#

private def designText (alpha extreme control : String) : String :=
    r#"{"design":"WHOLE_EVENT_DEPENDENCY_BLOCKS","family_alpha":""# ++
    alpha ++
    r#"","format":"scicert-flooding-r04-power-design/1","minimum_independent_blocks":{"EXTREME_CANDIDATE":2,"NO_FLOOD_CONTROL":2},"minimum_power":{"EXTREME_CANDIDATE":""# ++
    extreme ++
    r#"","NO_FLOOD_CONTROL":""# ++
    control ++
    r#""},"standardized_effect":{"arrival_recession":"1/2","event_severity":"1/2","flood_depth":"1/2","hydrograph":"1/2","inundation_extent":"1/2","no_flood_occurrence":"1/2"}}"#

private def requestText (charterPin designPin alpha embedded : String) : String :=
    r#"{"analysis":{"family_alpha":""# ++
    alpha ++
    r#"","power_design_sha256":""# ++
    designPin ++
    r#""},"case":"FLOODING","contracts":{"charter":""# ++
    charterPin ++
    r#""},"format":"scicert-formal-proof-request/1","power_design":"# ++
    embedded ++
    r#","regime_cell":"extreme_and_no_flood_events","status":"PREPARED_SOURCE_SCOPE","task_id":"PROOF-REQUEST-PILOT-FLOODING-R04"}"#

private def validDesign : Original :=
  original "sha256:b40b1561105b4d6cfeb30f56d68fb993726b25b30da1157428d26e049024e5c3" (designText "1/20" "4/5" "4/5")

private def validRequest : Original :=
  original "sha256:fda2a48d6f49cfecb18169aa07f40c1a1d8dab32d160ae64478d717058e0de9e"
    (requestText charter.measuredDigest validDesign.measuredDigest "1/20"
      (designText "1/20" "4/5" "4/5"))

private def riskDesign : Original :=
  original "sha256:c1f6c51b2739c0f01e1633e64fb53edc3be55ab2880627cbc77f2ed8821e8a11" (designText "1/10" "4/5" "4/5")

private def riskRequest : Original :=
  original "sha256:fe424379eebe89afdce1583ca4fbc43a69943466034606d53423c99390377027"
    (requestText charter.measuredDigest riskDesign.measuredDigest "1/10"
      (designText "1/10" "4/5" "4/5"))

private def extremeDesign : Original :=
  original "sha256:2acf5d02a5ba0a3264391191fdb65b2d6477c4decd69e3687b76e973b2087979" (designText "1/20" "3/4" "4/5")

private def extremeRequest : Original :=
  original "sha256:f0b8d625474be583ffaa39c8c67e57073263da92278bafe73b157b5fa812dd63"
    (requestText charter.measuredDigest extremeDesign.measuredDigest "1/20"
      (designText "1/20" "3/4" "4/5"))

private def noFloodDesign : Original :=
  original "sha256:560883f2fda9e7bbecad553bb9241950a688ba4347d6ce7227b476d882642aac" (designText "1/20" "4/5" "3/4")

private def noFloodRequest : Original :=
  original "sha256:3e476a75d9cfe1adccfbdc93d57821f53a1dfaf31ca386021d39b18aa0720b0b"
    (requestText charter.measuredDigest noFloodDesign.measuredDigest "1/20"
      (designText "1/20" "4/5" "3/4"))

private def designProjectionRequest : Original :=
  original "sha256:9b7185f5b50fd0718c07996391a4aa721315318689448b818d3f183974b2100e"
    (requestText charter.measuredDigest validDesign.measuredDigest "1/20"
      (designText "1/20" "4/5" "3/4"))

private def analysisProjectionRequest : Original :=
  original "sha256:b449b3391eb9498ea6f3affbe4813478d65c6a16fbb14d5c88b0f3b656909fe2"
    (requestText charter.measuredDigest validDesign.measuredDigest "1/10"
      (designText "1/20" "4/5" "4/5"))

private def duplicateRequest : Original :=
  original "sha256:7ba00d05b16bb34a1545f3e2707851cdd24387b969a4986e0ae7b14932cf1500"
    (requestText duplicateCharter.measuredDigest validDesign.measuredDigest "1/20"
      (designText "1/20" "4/5" "4/5"))

private def admitted (request charter design : Original) : Bool :=
  (check request.measuredDigest request charter design {}).isSome

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem accepts_charter_limits_at_equality :
    admitted validRequest charter validDesign = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rejects_excessive_family_risk :
    admitted riskRequest charter riskDesign = false := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rejects_either_weak_stratum :
    admitted extremeRequest charter extremeDesign = false ∧
    admitted noFloodRequest charter noFloodDesign = false := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rejects_substituted_originals :
    (check riskRequest.measuredDigest validRequest charter validDesign {}).isSome = false ∧
    admitted validRequest duplicateCharter validDesign = false ∧
    admitted validRequest charter riskDesign = false := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem rejects_inconsistent_or_ambiguous_projections :
    admitted designProjectionRequest charter validDesign = false ∧
    admitted analysisProjectionRequest charter validDesign = false ∧
    admitted duplicateRequest duplicateCharter validDesign = false := by
  decide +kernel

#print axioms accepts_charter_limits_at_equality
#print axioms rejects_excessive_family_risk
#print axioms rejects_either_weak_stratum
#print axioms rejects_substituted_originals
#print axioms rejects_inconsistent_or_ambiguous_projections

end GeoLean.Flooding.R04.AdoptedRiskPowerFixture
