import GeoLean.RiverFormation.R03.SurveyCorridorOriginals

/-! Rational byte-original controls for corridor classification and custody joins. -/
namespace GeoLean.RiverFormation.R03.SurveyCorridorOriginals.Controls

open RouteOriginals (Documents Original)
open SnapshotEnclosure (EdgeState)

set_option maxRecDepth 30000
set_option maxHeartbeats 72000000

private def original (pin bytes : String) : Original := ⟨pin, bytes.toUTF8.data.toList⟩

private def request : Original := original
  "sha256:bf59086255591a99eaf00696b983869692103f17106e96294460a8a0fbefdbb7"
  r#"controlled envelope request outside corridor scope"#

private def forecast : Original := original
  "sha256:fcf480984eacf79280eea93f4936ed0a101a3da9dbc2a916eca4fd83b13b3987"
  r#"controlled forecast outside corridor scope"#

private def report : Original := original
  "sha256:039ae231b7c833c7ca91a2454239acf5003271e4df885844d987cef68cd4a93d"
  r#"controlled report outside corridor scope"#

private def surveyBefore : Original := original
  "sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583"
  r#"selected pre-survey archive carrier"#

private def surveyAfter : Original := original
  "sha256:1b71de2e520a3ec180c31c4cc207edfa3da173ad1f5c01a468785b465f02fc15"
  r#"selected post-survey archive carrier"#

private def chart : Original := original
  "sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b"
  r#"{"edges":[{"downstream":"old","id":"a_old","upstream":"root"},{"downstream":"new","id":"b_new","upstream":"root"}],"format":"scicert-river-r03-network-chart/1","horizontal_datum":"EPSG:26910","nodes":["root","old","new"],"outlet_nodes":["old","new"],"reach_id":"test-reach","time_epoch":"utc","vertical_datum":"datum"}"#

private def design : Original := original
  "sha256:9ca37c2341554a61315c76153a627be4014b6b410bee133001ef9e3bd6c3d724"
  r#"{"chart_sha256":"sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b","corridors":[{"downstream_m":["4/1","0/1"],"id":"a_old","max_abs_cross_m2":"2/1","upstream_m":["0/1","0/1"]},{"downstream_m":["4/1","10/1"],"id":"b_new","max_abs_cross_m2":"2/1","upstream_m":["0/1","10/1"]}],"format":"scicert-river-r03-survey-corridors/1","projected_crs":"EPSG:26910"}"#

private def projectionBefore : Original := original
  "sha256:de25b6dd14b85e2c5bce42562243ba7c19fef15442ab4a34eb60183e9780ca70"
  r#"{"format":"scicert-river-r03-survey-centerline-projection/1","lines_m":[[["-1/1","0/1"],["5/1","0/1"]]],"survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583"}"#

private def projectionAfter : Original := original
  "sha256:9de8d78a0e95078919f4a0cd4a4b4cdca1d52c8aaf83c8d3b6bff5825150eace"
  r#"{"format":"scicert-river-r03-survey-centerline-projection/1","lines_m":[[["5/1","10/1"],["-1/1","10/1"]]],"survey_sha256":"sha256:1b71de2e520a3ec180c31c4cc207edfa3da173ad1f5c01a468785b465f02fc15"}"#

private def foreignProjection : Original := original
  "sha256:3d6528def7b8eac6ee10092d40af273a3349bf8da90961a8e7d34317947b921d"
  r#"{"format":"scicert-river-r03-survey-centerline-projection/1","lines_m":[[["-1/1","0/1"],["5/1","0/1"]]],"survey_sha256":"sha256:1b71de2e520a3ec180c31c4cc207edfa3da173ad1f5c01a468785b465f02fc15"}"#

private def registrationBefore : Original := original
  "sha256:d089d67fcc1bb507fb6bf7051a38b886c0c9f96f96903122ec0db0b767374e96"
  r#"{"acquired_s":["10/1","11/1"],"available_s":"12/1","centerline_projection_sha256":"sha256:de25b6dd14b85e2c5bce42562243ba7c19fef15442ab4a34eb60183e9780ca70","complete_edge_ids":["a_old","b_new"],"coordinate_radius_m":"1/10","empty_feature_ids":[],"format":"scicert-river-r03-survey-corridor-registration/2","layer":"river","survey_design_sha256":"sha256:9ca37c2341554a61315c76153a627be4014b6b410bee133001ef9e3bd6c3d724","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583"}"#

private def registrationAfter : Original := original
  "sha256:1b7c69616976a29c0b8246ec07bbbc9cd45a556c6d768b87151817e122475224"
  r#"{"acquired_s":["20/1","21/1"],"available_s":"22/1","centerline_projection_sha256":"sha256:9de8d78a0e95078919f4a0cd4a4b4cdca1d52c8aaf83c8d3b6bff5825150eace","complete_edge_ids":["a_old","b_new"],"coordinate_radius_m":"1/10","empty_feature_ids":[],"format":"scicert-river-r03-survey-corridor-registration/2","layer":"river","survey_design_sha256":"sha256:9ca37c2341554a61315c76153a627be4014b6b410bee133001ef9e3bd6c3d724","survey_sha256":"sha256:1b71de2e520a3ec180c31c4cc207edfa3da173ad1f5c01a468785b465f02fc15"}"#

private def emptyRegistration : Original := original
  "sha256:7d9d11de67a7a85fd6a8b9092342e99fb6a4168b07b7ce6f7e00df40cbc0f7c4"
  r#"{"acquired_s":["10/1","11/1"],"available_s":"12/1","centerline_projection_sha256":"sha256:de25b6dd14b85e2c5bce42562243ba7c19fef15442ab4a34eb60183e9780ca70","complete_edge_ids":["a_old","b_new"],"coordinate_radius_m":"1/10","empty_feature_ids":[41],"format":"scicert-river-r03-survey-corridor-registration/2","layer":"river","survey_design_sha256":"sha256:9ca37c2341554a61315c76153a627be4014b6b410bee133001ef9e3bd6c3d724","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583"}"#

private def foreignRegistration : Original := original
  "sha256:0751d049ad0d623768475ad35a615143830b5818993abe1deb2f17dbaddab8cc"
  r#"{"acquired_s":["10/1","11/1"],"available_s":"12/1","centerline_projection_sha256":"sha256:3d6528def7b8eac6ee10092d40af273a3349bf8da90961a8e7d34317947b921d","complete_edge_ids":["a_old","b_new"],"coordinate_radius_m":"1/10","empty_feature_ids":[],"format":"scicert-river-r03-survey-corridor-registration/2","layer":"river","survey_design_sha256":"sha256:9ca37c2341554a61315c76153a627be4014b6b410bee133001ef9e3bd6c3d724","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583"}"#

private def before : Original := original
  "sha256:a3a8b1b0706c5c46f5ccb2a6d20e1d15f1045e20943fbc7f5a440f96f4de60c8"
  r#"{"acquired_s":["10/1","11/1"],"available_s":"12/1","chart_sha256":"sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b","edge_states":[{"id":"a_old","state":"PRESENT"},{"id":"b_new","state":"ABSENT"}],"format":"scicert-river-r03-connectivity-snapshot/1","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583","survey_to_chart_sha256":"sha256:d089d67fcc1bb507fb6bf7051a38b886c0c9f96f96903122ec0db0b767374e96"}"#

private def after : Original := original
  "sha256:77601a6912d9556db3049e664c6203b4e199e304698cd3c43525b8404afdf3fc"
  r#"{"acquired_s":["20/1","21/1"],"available_s":"22/1","chart_sha256":"sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b","edge_states":[{"id":"a_old","state":"ABSENT"},{"id":"b_new","state":"PRESENT"}],"format":"scicert-river-r03-connectivity-snapshot/1","survey_sha256":"sha256:1b71de2e520a3ec180c31c4cc207edfa3da173ad1f5c01a468785b465f02fc15","survey_to_chart_sha256":"sha256:1b7c69616976a29c0b8246ec07bbbc9cd45a556c6d768b87151817e122475224"}"#

private def forgedStates : Original := original
  "sha256:39744056a7110d9288501e616d00b6c25bca074921ba06035eb5b30928697c49"
  r#"{"acquired_s":["10/1","11/1"],"available_s":"12/1","chart_sha256":"sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b","edge_states":[{"id":"a_old","state":"ABSENT"},{"id":"b_new","state":"PRESENT"}],"format":"scicert-river-r03-connectivity-snapshot/1","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583","survey_to_chart_sha256":"sha256:d089d67fcc1bb507fb6bf7051a38b886c0c9f96f96903122ec0db0b767374e96"}"#

private def emptySafe : Original := original
  "sha256:3c57893e7e5d4e83958db964601cbe1ea4030560c51e10317ae15e9e7e30c146"
  r#"{"acquired_s":["10/1","11/1"],"available_s":"12/1","chart_sha256":"sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b","edge_states":[{"id":"a_old","state":"PRESENT"},{"id":"b_new","state":"UNRESOLVED"}],"format":"scicert-river-r03-connectivity-snapshot/1","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583","survey_to_chart_sha256":"sha256:7d9d11de67a7a85fd6a8b9092342e99fb6a4168b07b7ce6f7e00df40cbc0f7c4"}"#

private def emptyForged : Original := original
  "sha256:8d7fb8a6b12d9e8add6bf765482f9bca798b8eab25349e8691c694da7b415dea"
  r#"{"acquired_s":["10/1","11/1"],"available_s":"12/1","chart_sha256":"sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b","edge_states":[{"id":"a_old","state":"PRESENT"},{"id":"b_new","state":"ABSENT"}],"format":"scicert-river-r03-connectivity-snapshot/1","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583","survey_to_chart_sha256":"sha256:7d9d11de67a7a85fd6a8b9092342e99fb6a4168b07b7ce6f7e00df40cbc0f7c4"}"#

private def clockForged : Original := original
  "sha256:c99319b9cfca90ff0e58b76a59b5ce26140369a737b31446ac22b33390d8e301"
  r#"{"acquired_s":["11/1","12/1"],"available_s":"13/1","chart_sha256":"sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b","edge_states":[{"id":"a_old","state":"PRESENT"},{"id":"b_new","state":"ABSENT"}],"format":"scicert-river-r03-connectivity-snapshot/1","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583","survey_to_chart_sha256":"sha256:d089d67fcc1bb507fb6bf7051a38b886c0c9f96f96903122ec0db0b767374e96"}"#

private def foreignSurvey : Original := original
  "sha256:70ae367034d6d71d36720d76a70253f18a4f9a0f9ca4fe785b228c3694891982"
  r#"{"acquired_s":["10/1","11/1"],"available_s":"12/1","chart_sha256":"sha256:8a69fa184b4a6e441347ed1577e34b252946f21ee715c481e9834489b28d239b","edge_states":[{"id":"a_old","state":"PRESENT"},{"id":"b_new","state":"ABSENT"}],"format":"scicert-river-r03-connectivity-snapshot/1","survey_sha256":"sha256:83192a88f8aa7195e5b6bb905ceb716d8047436d83003005cddefb202a5e8583","survey_to_chart_sha256":"sha256:0751d049ad0d623768475ad35a615143830b5818993abe1deb2f17dbaddab8cc"}"#

private def selected (first firstRegistration firstProjection : Original) : Documents :=
  ⟨request, chart, forecast, first, after, report,
    [design, firstRegistration, registrationAfter, firstProjection, projectionAfter, surveyBefore, surveyAfter]⟩

/-- The exact original ordered states are reproduced, including the reverse-traversed after line. -/
theorem exact_projected_roster :
    reopen (selected before registrationBefore projectionBefore) design.measuredDigest = some
      ([("a_old", .present), ("b_new", .absent)], [("a_old", .absent), ("b_new", .present)]) := by
  decide +kernel

/-- Mutating the submitted states with the same original surveys cannot manufacture a switch. -/
theorem changed_snapshot_refused : check (selected forgedStates registrationBefore projectionBefore)
    design.measuredDigest = false := by
  decide +kernel

/-- An empty feature prevents the completeness premise from establishing a closed edge. -/
theorem empty_feature_stays_open : check (selected emptySafe emptyRegistration projectionBefore)
    design.measuredDigest = true ∧ check (selected emptyForged emptyRegistration projectionBefore)
    design.measuredDigest = false := by
  decide +kernel

/-- A coherently pinned projection under the wrong survey subject still refuses. -/
theorem foreign_projection_refused : check (selected foreignSurvey foreignRegistration foreignProjection)
    design.measuredDigest = false := by
  decide +kernel

/-- The original acquisition and availability text must match its registration. -/
theorem changed_snapshot_clock_refused : check (selected clockForged registrationBefore projectionBefore)
    design.measuredDigest = false := by
  decide +kernel

/-- Endpoints on two distinct line parts may leave both gates possible without establishing a span. -/
theorem separate_lines_do_not_establish_a_span : classify
    ⟨"", 1/10, ["edge"], []⟩ [[(-1, 0), (1, 0)], [(3, 0), (5, 0)]] ⟨"edge", (0, 0), (4, 0), 2⟩ =
    .unresolved := by
  decide +kernel

end GeoLean.RiverFormation.R03.SurveyCorridorOriginals.Controls

#print axioms GeoLean.RiverFormation.R03.SurveyCorridorOriginals.Controls.exact_projected_roster
#print axioms GeoLean.RiverFormation.R03.SurveyCorridorOriginals.Controls.changed_snapshot_refused
#print axioms GeoLean.RiverFormation.R03.SurveyCorridorOriginals.Controls.empty_feature_stays_open
#print axioms GeoLean.RiverFormation.R03.SurveyCorridorOriginals.Controls.foreign_projection_refused
#print axioms GeoLean.RiverFormation.R03.SurveyCorridorOriginals.Controls.changed_snapshot_clock_refused
#print axioms GeoLean.RiverFormation.R03.SurveyCorridorOriginals.Controls.separate_lines_do_not_establish_a_span
