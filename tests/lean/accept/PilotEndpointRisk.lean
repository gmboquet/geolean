import GeoLean.Statistics.PilotEndpointSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.PilotEndpointRiskFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open PilotEndpointRisk PilotEndpointSource
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Wire MeasureTheory Set
open scoped unitInterval

set_option maxRecDepth 80000
set_option maxHeartbeats 50000000

private def fireRequest := include_str "../../fixtures/pilot_endpoint_risk/fire-pass-request.json"
private def fireReport := include_str "../../fixtures/pilot_endpoint_risk/fire-pass-report.json"
private def fireAdverseRequest := include_str "../../fixtures/pilot_endpoint_risk/fire-adverse-request.json"
private def fireAdverseReport := include_str "../../fixtures/pilot_endpoint_risk/fire-adverse-report.json"
private def bloomRequest := include_str "../../fixtures/pilot_endpoint_risk/bloom-pass-request.json"
private def bloomReport := include_str "../../fixtures/pilot_endpoint_risk/bloom-pass-report.json"
private def bloomInterimRequest := include_str "../../fixtures/pilot_endpoint_risk/bloom-interim-request.json"
private def bloomInterimReport := include_str "../../fixtures/pilot_endpoint_risk/bloom-interim-report.json"
private def formationRequest := include_str "../../fixtures/pilot_endpoint_risk/formation-pass-request.json"
private def formationReport := include_str "../../fixtures/pilot_endpoint_risk/formation-pass-report.json"

private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 32768}

private def studyOriginal : SourceIndex :=
  ⟨"sha256:96f7cdd506e07123ed30a711759c98a6322741de019746e1b59621261e6d02be", 152⟩

private def candidateOriginal : SourceIndex :=
  ⟨"sha256:942851bab0f220d6cb917d97114604de9589802667163b536609f5d8d8ac4958", 92⟩

private def lawOriginal : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩

private def procedureOriginal : SourceIndex :=
  ⟨"sha256:d196f3f0bc2515d397ffd647570e0a5a4fd7f5040d4b9c2a085605a0da18d3ea", 78⟩

private def scope : Scope :=
  ⟨studyOriginal, candidateOriginal, lawOriginal, procedureOriginal⟩

private def cohortOriginal : SourceIndex :=
  ⟨"sha256:07135c9a7d93254e724077ce08889d10e00b7638b9556bf7983858d7e3c75d1d", 875⟩

private def physicalOriginal : SourceIndex :=
  ⟨"sha256:2fdfb553451fc415eebac0ba784a208494c2794040e13521855486b32cb700c5", 1727⟩

private def development : SourceIndex :=
  ⟨"sha256:ef2b11eb46c62cf898e2843b4633dc5bab03f7f266951072824a461b30f39998", 67⟩

private def regimeOriginal : SourceIndex :=
  ⟨"sha256:5d97f20da67758f239b5fec87d3bf21eb7fd01793cbd1ca5f7d9b57b72308158", 84⟩

private def regime : Regime :=
  ⟨.wildfire, regimeOriginal, some 48⟩

private def block1Original : SourceIndex :=
  ⟨"sha256:92f239c2715ef4dd6da80c9340aee1b06a2be4b26fcb617b9b6e21751bf8e258", 707⟩

private def block1Dependence : SourceIndex :=
  ⟨"sha256:a9224b0da361716c3081f60aabc44881e6750ee0676b58f534d55a45f03bb467", 67⟩

private def block1Footprint : SourceIndex :=
  ⟨"sha256:fa65cfccad50174b618e220fcf73ab7f9f7fe8d881aa3dd88d42c802d39fab92", 56⟩

private def block1Time : SourceIndex :=
  ⟨"sha256:8b7bcd2cbb100a09bd39238630ae28bb19609d0757146bf55560665446cea4d5", 58⟩

private def block1Event : SourceIndex :=
  ⟨"sha256:135de0b433137407831a483837c988a216000a7803ca166ada5f838451421be4", 52⟩

private def block1Instrument : SourceIndex :=
  ⟨"sha256:3d12f20b7f3e2c0223eae368847cd270cd9e34c574bb5bc467017f1bd8e979a2", 52⟩

private def block1Observation : SourceIndex :=
  ⟨"sha256:d3f3785d71bac4d44fdaf64363831dffb8c79d2d407e2a6861c2948f345cabbf", 77⟩

private def block1 : CheckpointCampaign.Block :=
  ⟨block1Original, block1Dependence, ⟨block1Footprint, block1Time, block1Event, block1Instrument⟩, [block1Observation]⟩

private def block2Original : SourceIndex :=
  ⟨"sha256:e1d05a8e3e30039ff4a826655467f7e44f25a1ef08005bb9dd4e335b2a662296", 707⟩

private def block2Dependence : SourceIndex :=
  ⟨"sha256:2b38c46e2bcb13ad0fce9bf252c96c44a168d450bff8d1c2ca6382583cf9dd24", 69⟩

private def block2Footprint : SourceIndex :=
  ⟨"sha256:343bdb5b59230962e0014c59779310adb6c72e957b89bf56e4f5e530a5d0be00", 58⟩

private def block2Time : SourceIndex :=
  ⟨"sha256:8f1375d73be83eb412f97b55114ff48cac4fddb9b0f1441c6d739493ba3f4b42", 60⟩

private def block2Event : SourceIndex :=
  ⟨"sha256:08b98a0340985ba2e440a69c7b9e77cc2e02605adc905ba3fc8e97faba395e12", 54⟩

private def block2Instrument : SourceIndex :=
  ⟨"sha256:3d12f20b7f3e2c0223eae368847cd270cd9e34c574bb5bc467017f1bd8e979a2", 52⟩

private def block2Observation : SourceIndex :=
  ⟨"sha256:72814fd9fb57a630731ce1cf47bf5385d888133e5c14a5ca68fe4b30c964c6ad", 79⟩

private def block2 : CheckpointCampaign.Block :=
  ⟨block2Original, block2Dependence, ⟨block2Footprint, block2Time, block2Event, block2Instrument⟩, [block2Observation]⟩

private def physical : CheckpointCampaign.Roster :=
  ⟨physicalOriginal, [development], [block1, block2]⟩

private def powerOriginal : SourceIndex :=
  ⟨"sha256:0470636e8e5f384cdee7cbeaccb4de530def27f3e827784c10504a2ca9c50d66", 139⟩

private def coverageWarrant : SourceIndex :=
  ⟨"sha256:a60c20b1d76ac3b903ab2c52d60756f7965a917f128d0a2178b4f0e87cf9fd1e", 320⟩

private def countOriginal : SourceIndex :=
  ⟨"sha256:6b6670e818b82b8c8e4d061d8cff3520429b4f435c6bee7ebb1c0ed6827a496d", 59⟩

private def fixed : Stopping :=
  .fixed 1 countOriginal

private def authority : Authority :=
  .frequentist lawOriginal procedureOriginal coverageWarrant

private def earlyEvent : SourceIndex :=
  ⟨"sha256:c5a56709ea5f78d2f28c6f918a18ae537e06f0ae0b1b425c200556de8621608f", 37⟩

private def earlyWarrant : SourceIndex :=
  ⟨"sha256:328379500b82c0d46a0a3225db3566667c1d4a63789c06618c9ee62ba9216566", 67⟩

private def earlyMarginal : DependentRiskSource.Marginal :=
  ⟨earlyEvent, earlyWarrant, 1/20⟩

private def lateEvent : SourceIndex :=
  ⟨"sha256:dd5bf19ac6413d994e9683cfe11e4f323439de9cb93c98c113e4ca1816300e7b", 37⟩

private def lateWarrant : SourceIndex :=
  ⟨"sha256:528e313c9a0730c67f23685d3c7297d90bea4dbd32559b8deaef5ed063c8bb7f", 72⟩

private def lateMarginal : DependentRiskSource.Marginal :=
  ⟨lateEvent, lateWarrant, 1/10⟩

private def occurrenceRegistrationOriginal : SourceIndex :=
  ⟨"sha256:c015ab84258b9d3bbf019ec0478ec658a591774b4fa66c79e21b8b45711e2f33", 335⟩

private def occurrenceCriterionOriginal : SourceIndex :=
  ⟨"sha256:0c1292a5da910ffd4b69e7c6e7943f6aa5b5206c2d2fb4dd5791e1009b80be5c", 1174⟩

private def occurrenceObservationOriginal : SourceIndex :=
  ⟨"sha256:ae38415da0829899d37bad9d2b104207a86834aa766fd8af1f9462c88ba1c7b8", 1144⟩

private def occurrenceRegistration : Registration :=
  ⟨occurrenceRegistrationOriginal, regime, .fireOccurrence, [block1Original]⟩

private def occurrenceCriterion : Criterion :=
  ⟨occurrenceCriterionOriginal, occurrenceRegistration, .difference {}, .atLeast, 1 / 2, 1, powerOriginal, 10, fixed, lawOriginal, procedureOriginal, coverageWarrant⟩

private def occurrenceObservation : Observation :=
  ⟨occurrenceObservationOriginal, occurrenceCriterionOriginal, occurrenceRegistrationOriginal, .difference {}, powerOriginal, some 20, 30, fixed, [block1Original], authority, some ⟨3 / 4, 1⟩⟩

private def occurrenceCase : Case :=
  ⟨occurrenceCriterion, occurrenceObservation, [⟨.numerical, earlyEvent⟩, ⟨.calibration, earlyEvent⟩]⟩

private def noEventRegistrationOriginal : SourceIndex :=
  ⟨"sha256:8d9613d8e49aeaf87ad08062ccd6cf9a25d156980b4b874792602ee52bc36a5b", 333⟩

private def noEventCriterionOriginal : SourceIndex :=
  ⟨"sha256:ac4b17f90bcbddd8ed99ac748af9c41e5932315cacb5d7566b5fcbde1d458b4a", 1171⟩

private def noEventObservationOriginal : SourceIndex :=
  ⟨"sha256:03df86e648ae716fd2ab530894478fd65154249846e41bc9a30a261b76b42f59", 1144⟩

private def noEventRegistration : Registration :=
  ⟨noEventRegistrationOriginal, regime, .fireNoEvent, [block2Original]⟩

private def noEventCriterion : Criterion :=
  ⟨noEventCriterionOriginal, noEventRegistration, .difference {}, .atMost, 1 / 2, 1, powerOriginal, 10, fixed, lawOriginal, procedureOriginal, coverageWarrant⟩

private def noEventObservation : Observation :=
  ⟨noEventObservationOriginal, noEventCriterionOriginal, noEventRegistrationOriginal, .difference {}, powerOriginal, some 20, 30, fixed, [block2Original], authority, some ⟨0, 1 / 4⟩⟩

private def noEventCase : Case :=
  ⟨noEventCriterion, noEventObservation, [⟨.sampling, earlyEvent⟩]⟩

private def spreadRegistrationOriginal : SourceIndex :=
  ⟨"sha256:133682b40fe530e3774ca4bb4c4ed9fcf7f3b36ea813afd2b2c66abbed3be736", 343⟩

private def spreadCriterionOriginal : SourceIndex :=
  ⟨"sha256:47e46d6272ab84bac3d37b5811abcb50519999e97070e32e682b35b2874d1d20", 1182⟩

private def spreadObservationOriginal : SourceIndex :=
  ⟨"sha256:9bcf86bbf1f787d8ad69d3d481c7c238792905da82b875bd07880fb2e5cd4c4e", 1144⟩

private def spreadRegistration : Registration :=
  ⟨spreadRegistrationOriginal, regime, .fireConditionalSpread, [block1Original]⟩

private def spreadCriterion : Criterion :=
  ⟨spreadCriterionOriginal, spreadRegistration, .difference {length := 1}, .atLeast, 1 / 2, 1, powerOriginal, 10, fixed, lawOriginal, procedureOriginal, coverageWarrant⟩

private def spreadObservation : Observation :=
  ⟨spreadObservationOriginal, spreadCriterionOriginal, spreadRegistrationOriginal, .difference {length := 1}, powerOriginal, some 20, 30, fixed, [block1Original], authority, some ⟨3 / 4, 1⟩⟩

private def spreadCase : Case :=
  ⟨spreadCriterion, spreadObservation, [⟨.rareEvent, lateEvent⟩, ⟨.forcing, lateEvent⟩, ⟨.execution, lateEvent⟩, ⟨.selection, earlyEvent⟩]⟩

private def negativeSpreadOriginal : SourceIndex :=
  ⟨"sha256:c99a61b732229d3b86c4ef23df2459ad1fa67d91fbedc12435c992b536a7b578", 1152⟩

private def adverseSpread : Case :=
  {spreadCase with observation := {spreadObservation with original := negativeSpreadOriginal, estimate := some ⟨0, 1 / 4⟩}}

private def cohort : Cohort :=
  ⟨cohortOriginal, physical, [regime], [⟨block1, regime, .event⟩, ⟨block2, regime, .noEvent⟩],
    [occurrenceRegistration, noEventRegistration, spreadRegistration]⟩

private def risk : DependentRiskSource.Declaration :=
  ⟨lawOriginal, [earlyEvent, earlyEvent, earlyEvent, lateEvent, lateEvent, lateEvent, earlyEvent],
    [earlyMarginal, lateMarginal], 3 / 20⟩

private def selected : Declaration :=
  ⟨scope, cohort, [occurrenceCase, noEventCase, spreadCase], risk⟩

private def selectedAdverse : Declaration :=
  {selected with cases := [occurrenceCase, noEventCase, adverseSpread]}


private def originalResult (entry : Case) (decision : Decision) : Result :=
  ⟨entry.criterion.registration.original, entry.criterion.original, entry.observation.original, decision⟩

private def passing : Report :=
  ⟨selected, [originalResult occurrenceCase .pass, originalResult noEventCase .pass, originalResult spreadCase .pass],
    .pass, 3 / 20⟩
private def adverse : Report :=
  ⟨selectedAdverse, [originalResult occurrenceCase .pass, originalResult noEventCase .pass,
    originalResult adverseSpread .adverse], .adverse, 3 / 20⟩

private def checked : OriginalCertificate (raw fireRequest) (raw fireReport) limits :=
  ⟨selected, passing, by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private def checkedAdverse : OriginalCertificate (raw fireAdverseRequest) (raw fireAdverseReport) limits :=
  ⟨selectedAdverse, adverse, by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

private def accepts (request report : String) (outcomes : List (Endpoint × Decision)) (overall : Decision) : Bool :=
  match replay (raw request) (raw report) limits with
  | .ok cert =>
    decide ((cert.selected.cases.zip cert.report.endpoints).map
      (fun (entry, result) => (entry.criterion.registration.endpoint, result.decision)) = outcomes ∧
      cert.report.overall = overall ∧ cert.report.conditionalRiskUpper = 3 / 20)
  | .error _ => false

#guard accepts fireRequest fireReport
  [(.fireOccurrence, .pass), (.fireNoEvent, .pass), (.fireConditionalSpread, .pass)] .pass
#guard accepts fireAdverseRequest fireAdverseReport
  [(.fireOccurrence, .pass), (.fireNoEvent, .pass), (.fireConditionalSpread, .adverse)] .adverse
#guard accepts bloomRequest bloomReport
  [(.bloomSpecies, .pass), (.bloomToxin, .pass), (.bloomNoEvent, .pass)] .pass
#guard accepts bloomInterimRequest bloomInterimReport
  [(.bloomSpecies, .pass), (.bloomToxin, .unresolved), (.bloomNoEvent, .pass)] .unresolved
#guard accepts formationRequest formationReport
  [(.riverPathway, .pass), (.riverTiming, .pass), (.reservoirCharge, .pass), (.dryHole, .pass)] .pass

private def earlyBad : Set I := {draw | (draw : ℝ) ≤ 1 / 20}
private def lateBad : Set I := {draw | (draw : ℝ) ≤ 9 / 10}ᶜ

private theorem early_measurable : MeasurableSet earlyBad :=
  measurableSet_le measurable_subtype_coe measurable_const
private theorem late_measurable : MeasurableSet lateBad :=
  (measurableSet_le measurable_subtype_coe measurable_const).compl

private theorem early_mass : UniformUnit.law.real earlyBad = 1 / 20 :=
  UniformUnit.threshold_mass _ (by norm_num) (by norm_num)

private theorem late_mass : UniformUnit.law.real lateBad = 1 / 10 := by
  let early : Set I := {draw | (draw : ℝ) ≤ 9 / 10}
  have measured : MeasurableSet early := measurableSet_le measurable_subtype_coe measurable_const
  have covered : UniformUnit.law.real early = 9 / 10 := UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  have partition := measureReal_add_measureReal_compl (μ := UniformUnit.law) measured
  rw [measureReal_univ_eq_one, covered] at partition
  change UniformUnit.law.real earlyᶜ = _
  linarith

private theorem events_differ : lateEvent ≠ earlyEvent := by decide +kernel

private def resolve (original : SourceIndex) : Set I :=
  if original = earlyEvent then earlyBad else if original = lateEvent then lateBad else ∅

private noncomputable def riskMeaning : DependentRiskSource.Interpretation (Ω := I) risk where
  lawOriginal := lawOriginal
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  event := resolve
  measurable_events := by
    intro original _
    unfold resolve
    split_ifs
    · exact early_measurable
    · exact late_measurable
    · exact MeasurableSet.empty
  marginals := by
    intro entry enrolled
    change entry ∈ [earlyMarginal, lateMarginal] at enrolled
    simp only [List.mem_cons, List.not_mem_nil, or_false] at enrolled
    rcases enrolled with rfl | rfl
    · exact ⟨by norm_num [earlyMarginal, resolve, early_mass]⟩
    · exact ⟨by norm_num [lateMarginal, resolve, events_differ, late_mass]⟩

private noncomputable def idealScore (entry : Case) (draw : I) : ℝ := by
  classical
  exact if draw ∈ DependentRiskSource.eventUnion resolve entry.events then
    match entry.criterion.direction with
    | .atLeast => 0
    | .atMost => 1
  else
    match entry.criterion.direction with
    | .atLeast => 7 / 8
    | .atMost => 1 / 8

private noncomputable def meaning : Interpretation I selected where
  originals := scope
  exact_scope := rfl
  jointRisk := riskMeaning
  target := fun entry draw => ⟨idealScore entry draw⟩
  encloses := by
    classical
    intro entry enrolled draw safe band observed
    have safeEvents : draw ∉ DependentRiskSource.eventUnion resolve entry.events := safe
    change band.Contains (idealScore entry draw)
    rw [idealScore, if_neg safeEvents]
    change entry ∈ [occurrenceCase, noEventCase, spreadCase] at enrolled
    simp only [List.mem_cons, List.not_mem_nil, or_false] at enrolled
    rcases enrolled with rfl | rfl | rfl
    · change some (⟨3 / 4, 1⟩ : Band) = some band at observed
      cases observed
      norm_num [Band.Contains, occurrenceCase, occurrenceCriterion]
    · change some (⟨0, 1 / 4⟩ : Band) = some band at observed
      cases observed
      norm_num [Band.Contains, noEventCase, noEventCriterion]
    · change some (⟨3 / 4, 1⟩ : Band) = some band at observed
      cases observed
      norm_num [Band.Contains, spreadCase, spreadCriterion]

theorem original_pilot_joint_failure_bound :
    UniformUnit.law.real meaning.missedEndpoint ≤ (3 / 20 : ℝ) := by
  have result := (checked.conditional_joint_failure meaning rfl).bound
  simpa only [checked, passing, meaning, riskMeaning, Rat.cast_div, Rat.cast_ofNat] using result

theorem original_spread_failure_is_retained :
    checkedAdverse.report.overall = .adverse ∧
      checkedAdverse.report.endpoints.map Result.decision = [.pass, .pass, .adverse] := ⟨rfl, rfl⟩

theorem spread_and_no_event_use_different_controls :
    Endpoint.eligibleControl .fireConditionalSpread .noEvent = false ∧
      Endpoint.eligibleControl .fireNoEvent .event = false := ⟨rfl, rfl⟩

private def refusal (request report : String) : Option Failure :=
  match replay (raw request) (raw report) limits with
  | .ok _ => none
  | .error error => some error

private def changeFire (original replacement : String) : Option Failure :=
  refusal (fireRequest.replace original replacement) (fireReport.replace original replacement)

private def originalJson (source : SourceIndex) : String :=
  "{\"bytes\":" ++ toString source.bytes ++ ",\"sha256\":\"" ++ source.digest ++ "\"}"

private def resultJson (entry : Case) (outcome : String) : String :=
  r#"{"criterion":"# ++ originalJson entry.criterion.original ++ r#","decision":""# ++ outcome ++
  r#"","observation":"# ++ originalJson entry.observation.original ++
  r#","registration":"# ++ originalJson entry.criterion.registration.original ++ "}"

private def frequentistOriginal : String :=
  r#"{"kind":"frequentist","law":"# ++ originalJson lawOriginal ++ r#","procedure":"# ++
  originalJson procedureOriginal ++ r#","warrant":"# ++ originalJson coverageWarrant ++ "}"

private def posteriorOriginal : String :=
  r#"{"kind":"posterior","law":"# ++ originalJson lawOriginal ++ r#","model":"# ++
  originalJson procedureOriginal ++ "}"

#guard changeFire (originalJson block2Dependence) (originalJson block1Dependence) == some .invalidDeclaration
#guard changeFire (originalJson block2Observation) (originalJson block1Observation) == some .invalidDeclaration
#guard changeFire (r#""support":["# ++ originalJson block1Original ++ "]")
  (r#""support":["# ++ originalJson block1Original ++ "," ++ originalJson block1Original ++ "]") == some .invalidDeclaration
#guard changeFire r#""control":"no_event""# r#""control":"event""# == some .invalidDeclaration
#guard changeFire r#""control":"event""# r#""control":"no_event""# == some .invalidDeclaration
#guard changeFire r#""endpoint":"fire_no_event""# r#""endpoint":"fire_occurrence""# == some .invalidDeclaration
#guard refusal (bloomRequest.replace r#""lead_hours":24"# r#""lead_hours":null"#)
  (bloomReport.replace r#""lead_hours":24"# r#""lead_hours":null"#) == some .invalidDeclaration
#guard changeFire (r#""observed_blocks":["# ++ originalJson block2Original ++ "]")
  (r#""observed_blocks":["# ++ originalJson block1Original ++ "]") == some .invalidDeclaration
#guard changeFire (r#"{"kind":"rare_event","original":"# ++ originalJson lateEvent ++ "},") "" == some .invalidDeclaration
#guard changeFire r#""minimum_blocks":1"# r#""minimum_blocks":2"# == some .endpointsMismatch
#guard changeFire r#""frozen_at":10"# r#""frozen_at":20"# == some .endpointsMismatch
#guard changeFire r#""first_exposure":20"# r#""first_exposure":null"# == some .endpointsMismatch
#guard changeFire r#""count":1"# r#""count":2"# == some .endpointsMismatch
#guard changeFire frequentistOriginal posteriorOriginal == some .endpointsMismatch
#guard refusal bloomInterimRequest (bloomInterimReport.replace r#""decision":"open""# r#""decision":"pass""#) ==
  some .endpointsMismatch

#guard refusal fireRequest (fireReport.replace (originalJson candidateOriginal) (originalJson studyOriginal)) ==
  some .scopeMismatch
#guard refusal fireRequest (fireReport.replace (originalJson lawOriginal) (originalJson procedureOriginal)) ==
  some .scopeMismatch
#guard refusal fireRequest (fireReport.replace (originalJson powerOriginal) (originalJson coverageWarrant)) ==
  some .scopeMismatch
#guard refusal fireRequest (fireReport.replace r#""dimension":[1,0,0,0,0,0,0]"#
  r#""dimension":[0,0,1,0,0,0,0]"#) == some .scopeMismatch
#guard refusal fireRequest fireAdverseReport == some .scopeMismatch
#guard refusal fireAdverseRequest (fireAdverseReport.replace ("," ++ resultJson adverseSpread "adverse") "") ==
  some .endpointsMismatch
#guard refusal fireRequest (fireReport.replace
  (resultJson occurrenceCase "pass" ++ "," ++ resultJson noEventCase "pass")
  (resultJson noEventCase "pass" ++ "," ++ resultJson occurrenceCase "pass")) == some .endpointsMismatch
#guard refusal fireAdverseRequest (fireAdverseReport.replace r#""overall":"adverse""# r#""overall":"pass""#) ==
  some .decisionMismatch
#guard refusal fireRequest (fireReport.replace r#""conditional_risk_upper":"3/20""# r#""conditional_risk_upper":"1/20""#) ==
  some .riskMismatch
#guard refusal fireRequest (fireReport.replace r#""overall":"# r#""field_qualification":true,"overall":"#) ==
  some .reportRejected
#guard refusal fireRequest (fireReport.replace r#""overall":"# r#""realized_target_membership":true,"overall":"#) ==
  some .reportRejected
#guard refusal fireReport fireReport == some .requestRejected

#print axioms original_pilot_joint_failure_bound
#print axioms original_spread_failure_is_retained
#print axioms spread_and_no_event_use_different_controls

end GeoLean.PilotEndpointRiskFixture
