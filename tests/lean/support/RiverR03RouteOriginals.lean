import GeoLean.RiverFormation.R03.RouteOriginals

open GeoLean.RiverFormation.R03.RouteOriginals
open GeoLean.RiverFormation.R03.SnapshotEnclosure (Result)

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def original (digest text : String) : Original := ⟨digest, text.toUTF8.data.toList⟩

private def legacy : Documents := {
  request := original "sha256:ca8e1ef0523301bde8330d03bbfa708cbfddb329a19f20b2c01874958085c746"
    (include_str "../../fixtures/river_formation_r03_route/request.json")
  chart := original "sha256:6914a12b1c80fd3541bfecbebe19cf63d7fc9ceb78aa56e1884985803be20ccc"
    (include_str "../../fixtures/river_formation_r03_route/chart.json")
  forecast := original "sha256:2f838505bd5820343a8614d764e1ec12f7ed4bae874baea923170940bf781bfa"
    (include_str "../../fixtures/river_formation_r03_route/forecast.json")
  before := original "sha256:4f50e6bb98f59584e61ed5db622a4fa9cd8785a0382c9b17d5da2f738531c064"
    (include_str "../../fixtures/river_formation_r03_route/before.json")
  after := original "sha256:8c69cef360b9097f24dac9b5bac4da53819cb7120bac00b61fc55e3c4809fc7e"
    (include_str "../../fixtures/river_formation_r03_route/after.json")
  report := original "sha256:5f37f460b5d937789ace894cda8d048b7963bf9a3b67f9744469464fa8338c00"
    (include_str "../../fixtures/river_formation_r03_route/report.json")
  supporting := [original "sha256:904aaa39c49883750e538caabf21d038e19a2b7980ebbfd4198bde68987a7c8a"
    (include_str "../../fixtures/river_formation_r03_route/model.txt"),
    original "sha256:c298c660bf16cc9bd6d4755f14cd50458abc9bad72f4e55b260d6b4b13500140"
    (include_str "../../fixtures/river_formation_r03_route/baseline-survey.txt"),
    original "sha256:30a7750e1674dd339839343a11adc48bb86e58e75784b9b82b6ff752b3b8e774"
    (include_str "../../fixtures/river_formation_r03_route/repeat-survey.txt"),
    original "sha256:02808681dc1e980f4c926922a0f41b82ee52f3dacc37042a5d3ce15f6a319194"
    (include_str "../../fixtures/river_formation_r03_route/registration.txt")]
}

private def dated : Documents := { legacy with
  request := original "sha256:ae2d9f9f26f6a6b97ec1a89536c67b06c13fca0d7f9946cfd00120b77c911f0f"
    (include_str "../../fixtures/river_formation_r03_route/dated-request.json")
  forecast := original "sha256:093852640fa144ee7f514f71ff428e29b5228e35d2a3a0aee9c8129bcb5ab080"
    (include_str "../../fixtures/river_formation_r03_route/dated-forecast.json")
  report := original "sha256:2f0fdf438b29c5d35d34ca5b7c464843ccb1faefa71bb7e3ef1cf2f0374e875c"
    (include_str "../../fixtures/river_formation_r03_route/dated-report.json")
  supporting := legacy.supporting ++ [original "sha256:d4d5b710c83f31bae7e6bd5a2d14f56821784efc3acc87efc2bfc047539f2371"
    (include_str "../../fixtures/river_formation_r03_route/dated-information.json")] }

private def uncertain : Documents := { legacy with
  request := original "sha256:8301571e7dfec7a4720d660d9da9b6cd8e09c49e3e9cb58b0c376a110cdf61bc"
    (include_str "../../fixtures/river_formation_r03_route/uncertain-request.json")
  after := original "sha256:21f4868f556647ea3baebf4d26e2c835f0655ae8795e2f560d7ed83be8964394"
    (include_str "../../fixtures/river_formation_r03_route/uncertain-after.json")
  report := original "sha256:5885419b2a0f61bfafa67cabc7a385b984934bf82a8d4056fd0fad415484fd6c"
    (include_str "../../fixtures/river_formation_r03_route/uncertain-report.json") }

private def optimistic : Documents := { dated with
  report := original "sha256:bcf6239960875cb858279f099556c6502ba709b4d64de266463bc28f7d42cce1"
    (include_str "../../fixtures/river_formation_r03_route/optimistic-report.json") }

private def promoted : Documents := { dated with
  report := original "sha256:9a6777eb2953108e00aad333cfc21f93b7596ead88c0590cb2a53775c5a166ae"
    (include_str "../../fixtures/river_formation_r03_route/promoted-report.json") }

private def restrictedInput : Documents := { dated with
  request := original "sha256:6f4e8491d83e18d7fb3965571464215c75aad5cdeb8f054913e8bcafa3505e94"
    (include_str "../../fixtures/river_formation_r03_route/restricted-request.json")
  forecast := original "sha256:83525522dcc67e1f0306d39fabedead036240d1c2bad072d5f075380fdeb20ff"
    (include_str "../../fixtures/river_formation_r03_route/restricted-forecast.json")
  supporting := legacy.supporting ++ [original "sha256:2ef2fbfa804433b917399c65d7e1c1c6e11f611e4640b7247bbb7c4a2f79b133"
    (include_str "../../fixtures/river_formation_r03_route/restricted-information.json")] }

private def lateInput : Documents := { dated with
  request := original "sha256:7e036c226188e71ed717b578098f56d715c8c5246b3af3c2f9bc0656749c0e65"
    (include_str "../../fixtures/river_formation_r03_route/late-request.json")
  forecast := original "sha256:52a0a922107fbf6ae300e82ccb535ce38f64e36067e53edcfd99c5233db10865"
    (include_str "../../fixtures/river_formation_r03_route/late-forecast.json")
  supporting := legacy.supporting ++ [original "sha256:493641a4ba046669dd50dffc8748762fd5ebd97b7f3f7c2df1d40dcb3146160d"
    (include_str "../../fixtures/river_formation_r03_route/late-information.json")] }

private inductive Outcome where
  | accepted (result : Result) (dated : Bool)
  | rejected (failure : Failure)
  deriving DecidableEq

private def observe (pins : List String) (documents : Documents) : Outcome :=
  match check pins documents {} with
  | .ok checked => .accepted checked.report.result checked.report.issuedInformation.isSome
  | .error failure => .rejected failure

theorem riverR03_legacyRouteOriginals : observe legacy.pins legacy = .accepted .supported false := by
  decide +kernel

theorem riverR03_datedRouteOriginals : observe dated.pins dated = .accepted .supported true := by
  decide +kernel

theorem riverR03_originalAmbiguousRoute : observe uncertain.pins uncertain = .accepted .unresolved false := by
  decide +kernel

theorem riverR03_rejectsForeignRouteReport : observe dated.pins optimistic = .rejected .originalMismatch := by
  decide +kernel

theorem riverR03_rejectsNarrowedRouteBracket : observe optimistic.pins optimistic = .rejected .calculationMismatch := by
  decide +kernel

theorem riverR03_rejectsIssuePromotion : observe promoted.pins promoted = .rejected .reportRejected := by
  decide +kernel

theorem riverR03_rejectsFollowupInIssuedInputs : observe restrictedInput.pins restrictedInput = .rejected .inputsRejected := by
  decide +kernel

theorem riverR03_rejectsLateIssuedInput : observe lateInput.pins lateInput = .rejected .inputsRejected := by
  decide +kernel

private def missingSurvey : Documents := { dated with supporting := dated.supporting.eraseIdx 2 }

theorem riverR03_requiresOriginalFollowupSurvey :
    observe missingSurvey.pins missingSurvey = .rejected .inputsRejected := by
  decide +kernel

#print axioms Checked.inputByteMeaning
#print axioms Checked.reportByteMeaning
#print axioms Checked.reportedIssueSound
#print axioms Checked.reportedOutletBounds
#print axioms Checked.reportedOutcomeSound
#print axioms Checked.reportedBracketSound
#print axioms riverR03_legacyRouteOriginals
#print axioms riverR03_datedRouteOriginals
#print axioms riverR03_originalAmbiguousRoute
#print axioms riverR03_rejectsForeignRouteReport
#print axioms riverR03_rejectsNarrowedRouteBracket
#print axioms riverR03_rejectsIssuePromotion
#print axioms riverR03_rejectsFollowupInIssuedInputs
#print axioms riverR03_rejectsLateIssuedInput
#print axioms riverR03_requiresOriginalFollowupSurvey
