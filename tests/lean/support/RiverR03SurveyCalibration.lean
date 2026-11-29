import GeoLean.RiverFormation.R03.SurveyCalibrationOriginals

open GeoLean.RiverFormation.R03
open GeoLean.RiverFormation.R03.SurveyCalibrationOriginals

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def original (digest text : String) : RouteOriginals.Original := ⟨digest, text.toUTF8.data.toList⟩

private def beforeRegistration : RouteOriginals.Original :=
  original "sha256:41bd7688cd6288069eedd0d86083871bff979465455be127bd30759be889e830"
    (include_str "../../fixtures/river_formation_r03_calibration/before-registration.json")

private def afterRegistration : RouteOriginals.Original :=
  original "sha256:6ac2b3c7a7293564420e4c682184f6af9db248d4b4d40583e1d0ccf22d0394ea"
    (include_str "../../fixtures/river_formation_r03_calibration/after-registration.json")

private def repeatSurvey : RouteOriginals.Original :=
  original "sha256:ac7e415a32ade30c264c33483cdb41525877080a81fc3eb8feb40affe6f6247d"
    (include_str "../../fixtures/river_formation_r03_calibration/repeat-survey.txt")

private def commonSupport : List RouteOriginals.Original :=
  [original "sha256:993c03ce51a21ff44dbbaba2577ebea9bd229a794211cce178cdb233887a1c14"
    (include_str "../../fixtures/river_formation_r03_calibration/model.txt"),
   original "sha256:44243112d58ae01249e4d59bc67a8e3181c5a56d8432d1eb52d846c4b9740d38"
    (include_str "../../fixtures/river_formation_r03_calibration/baseline-survey.txt"),
   original "sha256:810fa05d70742e42a32e9d1b6a25f91e9caa6c2c54b8bb4b80c1a7f3d985b7a4"
    (include_str "../../fixtures/river_formation_r03_calibration/information.json"), repeatSurvey, beforeRegistration]

private def route : RouteOriginals.Documents := {
  request := original "sha256:78c2825ba0cc224178f22af5020c2ea09292c4da3a3891d03e51fc724de82c83"
    (include_str "../../fixtures/river_formation_r03_calibration/request.json")
  chart := original "sha256:c531e06ee47978a042bb1b37c37cc757689297ee0e930533267b39af526b27cf"
    (include_str "../../fixtures/river_formation_r03_calibration/chart.json")
  forecast := original "sha256:6ecfddddbec185b3f58e0d49667a35887a254675853a7c8f993bdd20185869bf"
    (include_str "../../fixtures/river_formation_r03_calibration/forecast.json")
  before := original "sha256:25be364cbf0ed07d666030025edb8f0a1e0e7f1cae7cbf5da3b45ad0ffde3d1e"
    (include_str "../../fixtures/river_formation_r03_calibration/before.json")
  after := original "sha256:a94b6aca52f750e40c462a89415972db187b21b5936c3bd4c970925177405a46"
    (include_str "../../fixtures/river_formation_r03_calibration/after.json")
  report := original "sha256:bc4ac0d3ba78c237dd80cc56d755c7ac044122287b9ddf9b17d6f15f78c03ce6"
    (include_str "../../fixtures/river_formation_r03_calibration/report.json")
  supporting := commonSupport ++ [afterRegistration]
}

private def calibration : CalibrationDocuments := {
  selection := original "sha256:72486f1d7e308a237faae0472d1b59fc5b0eba6537b37f52b7b31a0eee8e43e5"
    (include_str "../../fixtures/river_formation_r03_calibration/selection.json")
  joint := original "sha256:87e8ea301ba46160fdb9b75d00e972d6bdff86161886542b7bc35757509807b4"
    (include_str "../../fixtures/river_formation_r03_calibration/joint.json")
  beforeRegistration := beforeRegistration
  afterRegistration := afterRegistration
  restrictedInputs := [repeatSurvey.measuredDigest]
}

private def selected : Documents := ⟨route, calibration⟩

private def late : Documents := { selected with calibration := { calibration with
    selection := original "sha256:e137645c2865b0b0c8cc802b810640af3205666bfceac2dd2a540e9f6cc8d0c5"
      (include_str "../../fixtures/river_formation_r03_calibration/late-selection.json")
    joint := original "sha256:a3595f8ba209cbca1a65ecf90d1ce2a4311750589537ac58c7618e7dc79b2396"
      (include_str "../../fixtures/river_formation_r03_calibration/late-joint.json") } }

private def indefinite : Documents := { selected with calibration := { calibration with
    selection := original "sha256:a61e4bccc38500c089fec39d24cde3c5cab3a4ebdbc4eafa3c0625c8087d51af"
      (include_str "../../fixtures/river_formation_r03_calibration/indefinite-selection.json")
    joint := original "sha256:4a57c9af3fcfea08ec0c1ba47087c75bcbc80c07ac46a71f3cb0c7bd0bce11d7"
      (include_str "../../fixtures/river_formation_r03_calibration/indefinite-joint.json") } }

private def independent : Documents := { selected with route := { route with
    report := original "sha256:f7b72781e10ace6b6deb0be7f362874f9bb70463a7b64f14dd9953fd7e5c8094"
      (include_str "../../fixtures/river_formation_r03_calibration/independent-report.json") } }

private def promoted : Documents := { selected with route := { route with
    report := original "sha256:bcba6b4b6dbd6934c2878988070cf8217942dce197606f56728911a6325dc122"
      (include_str "../../fixtures/river_formation_r03_calibration/promoted-report.json") } }

private def wrongRegistration : RouteOriginals.Original :=
  original "sha256:32bc5479e57e7e27626f519280936833635b543dc44025d46216b241acc544f1"
    (include_str "../../fixtures/river_formation_r03_calibration/wrong-datum-registration.json")

private def wrongDatum : Documents := {
  route := { route with
    request := original "sha256:c6a24ecd19e92010bf50362b04483e57b30577fd1ec1601a044200a0d2796a8d"
      (include_str "../../fixtures/river_formation_r03_calibration/wrong-datum-request.json")
    after := original "sha256:205019d128c77685c310a9c0646bc4d66a60c743a129a9ee9eb6afb982a73799"
      (include_str "../../fixtures/river_formation_r03_calibration/wrong-datum-after.json")
    supporting := commonSupport ++ [wrongRegistration] }
  calibration := { calibration with
    selection := original "sha256:bfa0012a983aff2d2327a20bb9a492aadc35c544338da495e3f12cb672d9b2ca"
      (include_str "../../fixtures/river_formation_r03_calibration/wrong-datum-selection.json")
    joint := original "sha256:d9ce143925ce1d6dcc6113504db94a3150e8bd387080f85130870ff1b6aa9e39"
      (include_str "../../fixtures/river_formation_r03_calibration/wrong-datum-joint.json")
    afterRegistration := wrongRegistration }
}

private def withheld : Documents := { selected with calibration := {
  calibration with restrictedInputs := [repeatSurvey.measuredDigest, afterRegistration.measuredDigest]
} }

private inductive Outcome where
  | accepted (result : SnapshotEnclosure.Result) (contrast : List (List ℚ))
  | rejected (failure : RouteOriginals.Failure)
  deriving DecidableEq

private def observe (documents : Documents) : Outcome :=
  match check documents.route.pins documents.calibration.pins documents {} with
  | .ok result => .accepted result.report.route.result result.report.calibration.contrast
  | .error failure => .rejected failure

theorem riverR03_calibratedRouteFromOriginals : observe selected = .accepted .supported [[10, 3], [3, 6]] := by
  decide +kernel

theorem riverR03_refusesIndependentInsteadOfJointContrast : observe independent = .rejected .calculationMismatch := by
  decide +kernel

theorem riverR03_refusesPromotionOfFitOnlyRegistration : observe promoted = .rejected .reportRejected := by
  decide +kernel

theorem riverR03_refusesLateOrWithheldCalibration :
    observe late = .rejected .inputsRejected ∧ observe withheld = .rejected .inputsRejected := by
  decide +kernel

theorem riverR03_refusesWrongDatumOrIndefiniteCovariance :
    observe wrongDatum = .rejected .inputsRejected ∧ observe indefinite = .rejected .inputsRejected := by
  decide +kernel

theorem riverR03_allowsSingularCommonCalibration :
    (RegistrationCovariance.checkJoint [[1,1,1,1], [1,1,1,1], [1,1,1,1], [1,1,1,1]]).map
      RegistrationCovariance.Joint.contrastRows = some [[0,0],[0,0]] := by
  decide +kernel

#print axioms RegistrationCovariance.Joint.contrast_nonnegative
#print axioms RegistrationCovariance.Joint.contrast_symmetric
#print axioms RegistrationCovariance.Joint.contrast_covariance
#print axioms Checked.reportByteMeaning
#print axioms Checked.calibrationInputByteMeaning
#print axioms Checked.calibrationChronology
#print axioms Checked.reportedContrast
#print axioms Checked.reportedCovariance
#print axioms Checked.reportedRoute
#print axioms riverR03_calibratedRouteFromOriginals
#print axioms riverR03_refusesIndependentInsteadOfJointContrast
#print axioms riverR03_refusesPromotionOfFitOnlyRegistration
#print axioms riverR03_refusesLateOrWithheldCalibration
#print axioms riverR03_refusesWrongDatumOrIndefiniteCovariance
#print axioms riverR03_allowsSingularCommonCalibration
