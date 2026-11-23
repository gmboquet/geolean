import GeoLeanExamples.StatisticalProgramTraces
import GeoLean.Statistics.InferenceSearchSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.InferenceSearchSourceFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request)
open GeoLean.Statistics.InferenceTargetSource
open GeoLean.Statistics.InferenceSearchSource
open GeoLean.Statistics
open GeoLean.Statistics.JointProxyInference (Band)
open MeasureTheory
open GeoLean.Wire
open Set
open scoped BigOperators unitInterval

set_option maxRecDepth 40000
set_option maxHeartbeats 12000000

private def limits : Limits := {bytes := 8192}
private def raw (text : String) := text.toUTF8.data.toList
private def outputType : GeoLean.Scientific.Measures.Ty := .difference ⟨0, 0, 0, 0, 0, 0, 0⟩

private def checkedRequest (text : String) (selected : Request)
    (source : Fields.decodeBytes decodeRequest (raw text) limits = some selected)
    (valid : selected.Valid) : RequestCertificate (raw text) limits :=
  ⟨selected, source, valid⟩

private def checkedResult {text : String} (request : RequestCertificate (raw text) limits)
    (textResult : String) (profile : Profile)
    (source : Fields.decodeBytes decodePacket (raw textResult) limits = some ⟨request.selected, profile⟩)
    (same : profile.Matches request.selected) :
    ResultCertificate decodePacket Profile.Matches request (raw textResult) :=
  ⟨⟨request.selected, profile⟩, source, rfl, same⟩

private def refCandidate : SourceIndex :=
  ⟨"sha256:4301ff1c4338f0b5299ab4ed53094c546fca8b6e4d14f8203dfcc019cb65c421", 87⟩
private def refEstimand : SourceIndex :=
  ⟨"sha256:f0b1ed349efcbcbf450b5480fb5deac612dcae008d90cc42b3d91d6996a0bece", 82⟩
private def refFeasibleClass : SourceIndex :=
  ⟨"sha256:b801a628a82aae6c02935fc4ceb7f9f0298b7eac0f0e8a6f0045ad679e6e2bf5", 64⟩
private def refFiltration : SourceIndex :=
  ⟨"sha256:a4ab956b6cd7d71a3f3d84734ef5fda1057c9480c43d3fdac03a360d309c1f6c", 93⟩
private def refFixedRule : SourceIndex :=
  ⟨"sha256:715dbe2076c4f30e184d947bc684d820b8decfce906785ad9f038aa470a77cb5", 55⟩
private def refGapEstimand : SourceIndex :=
  ⟨"sha256:cbfad1a09bdc04f58153071bd4a38f092918f09941c4cd1c4b3d2a05e5c521da", 83⟩
private def refImprovedNumeric : SourceIndex :=
  ⟨"sha256:32ca452426e4224ee8372f1753a77c9435fa86a1916afcb9e6594b87a2c89582", 82⟩
private def refImprovedPeer : SourceIndex :=
  ⟨"sha256:f71ceca9284fc2a990946bb7ed4dac42d952df2d9d9f84b78940c16eb8944e46", 79⟩
private def refImprovedRegistration : SourceIndex :=
  ⟨"sha256:bf2294595f92bbb8e85a01665e0237644c76719f825e7cd3872139d9a40a92cc", 663⟩
private def refImprovedTermination : SourceIndex :=
  ⟨"sha256:07869ddd55a80eed11a350501c4bb24021ca2703f01f2334803ed5fba47ab36b", 303⟩
private def refLaw : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩
private def refMaximumGlobal : SourceIndex :=
  ⟨"sha256:14f216b317b2fac6d21882b42a6104c6ad3fbab3aeb7b2cdca9debe1b0ec503f", 295⟩
private def refMaximumNumeric : SourceIndex :=
  ⟨"sha256:c14d091ed7b6de3cf9bc4b24c53e67c822eb5c667714f1fbdc5e8f1736b0b7af", 82⟩
private def refMaximumRegistration : SourceIndex :=
  ⟨"sha256:0784d5d8ed64f0af71e24ff91cebe720933c15553c31c34864f2a8d4e9cf75cb", 662⟩
private def refMaximumTermination : SourceIndex :=
  ⟨"sha256:34b102c018e003e5f1bc92eef025ea9a39cc6ebeb2ccdb05e59aeb19995cd2a7", 292⟩
private def refMethod : SourceIndex :=
  ⟨"sha256:8a0fd52020798d7e5084afe07dea0ec64594aec6c243bf2ccc5490ef449c43ff", 71⟩
private def refMinimumGlobal : SourceIndex :=
  ⟨"sha256:721dde215abff4350726e10818cdb154214a84a639e2a088e8067878783b7a4a", 296⟩
private def refMinimumNumeric : SourceIndex :=
  ⟨"sha256:4c718c004aa45c6c78ce1a55721ce31941c087f7e27fb3adacb9281976b9ba8b", 83⟩
private def refMinimumRegistration : SourceIndex :=
  ⟨"sha256:6bdc11e00bf0b61540c8b04c64dde12e643b326eeb01246cabfa05b9aa9fb3ee", 662⟩
private def refMinimumTermination : SourceIndex :=
  ⟨"sha256:f9f232a2c8311863fffafc8b6ed0d7b198fbb327d0024a6b4457fd92c1da095a", 292⟩
private def refObjective : SourceIndex :=
  ⟨"sha256:eff48a51f183b9a81058ad28de26c9fe8a6625a51a8d8c1f35b2eb2e44905050", 52⟩
private def refOptimizationCandidate : SourceIndex :=
  ⟨"sha256:1f53fee1aeb5296709555da6401f0708e1269e3066c9e8a502132cb21df13a7d", 101⟩
private def refRegisteredRule : SourceIndex :=
  ⟨"sha256:852417e035dff1b2e8d5774be13b01b8e301bf0fa1bc03b10072fd1c8a2539a0", 187⟩
private def refSearchMethod : SourceIndex :=
  ⟨"sha256:fa497718dc2bafdf3825cc500160ec0dea23eb9d21bf358ee186894fdd46e0c7", 104⟩
private def refSlot1 : SourceIndex :=
  ⟨"sha256:88d9fdb93c6a67c12052065f82740840d28d9273be76ba83f13c57189455d7dd", 351⟩
private def refStoppedTrace : SourceIndex :=
  ⟨"sha256:39ab43362091d83f57eb7f9d233f445367622793576dd928afa47ff4e8b414dd", 3992⟩
private def refStreamDeclinedProgramTrace : SourceIndex :=
  ⟨"sha256:c1af0664e5f11c22ae32de7c25d31b3ed166f99aae1e884775ecef14f64cdb11", 3900⟩
private def refStreamDeclinedRegistration : SourceIndex :=
  ⟨"sha256:a508eb756f516387437832c8fd144258b910fca7469c0ec47dfb33020d60996c", 1111⟩
private def refStreamFixedProgramTrace : SourceIndex :=
  ⟨"sha256:bb7ca91161b597e4039c669bee949d2183df73e46fdd5868fc3dbdc06ef2fd89", 4279⟩
private def refStreamFixedRegistration : SourceIndex :=
  ⟨"sha256:eb9a7931901b14bfa9022d76e78a5a619017f9c1c695310b6d9ea290ed4046f4", 880⟩
private def refStreamStoppedRegistration : SourceIndex :=
  ⟨"sha256:f02d20b65b099015f27850325b4242168b6c83d6023c62a0a43a298338dd96a9", 1110⟩
private def refStreamWindow : SourceIndex :=
  ⟨"sha256:ee12dfc523433eeb1e894e7ef8e0c69bc62f81f7c0163ad3c10eb1c4279c3ab4", 187⟩
private def refTimeUniform : SourceIndex :=
  ⟨"sha256:c8902e9bc89da89772300906387e179daa022fe37256097592bd6f6092cb12d3", 273⟩
private def refUnfinishedNumeric : SourceIndex :=
  ⟨"sha256:70e9c1d07d410e875eae411af655893122a41307e7513fa345dcafe9eb5d0f5c", 84⟩
private def refUnfinishedRegistration : SourceIndex :=
  ⟨"sha256:c1cbb7de801492b320db9b14f3e2f3b841179eda1928df22c29261909d035aec", 665⟩
private def refUnfinishedTermination : SourceIndex :=
  ⟨"sha256:21a488eda906de204d43322b7f7d862d0f7f7aa1fa275f109bea8c3bc9fd55a4", 214⟩
private def refWindowClock : SourceIndex :=
  ⟨"sha256:1c8b7aa5dd003525b796a17eed68af617d44ce553777a1c2430ed84ebf83ac46", 87⟩
private def refWindowStationary : SourceIndex :=
  ⟨"sha256:cee5138ad148e3c9dc50874450d45c1a2c5b473265d03c240c7a9083d940de36", 75⟩
private def refWindowVarying : SourceIndex :=
  ⟨"sha256:846a8a4c32026ac25126bdb73e0107aba7750d933e434961b4881cca781ba0fc", 99⟩

private def requestTextMinimum := include_str "../../fixtures/inference_search/minimum-request.json"
private def resultTextMinimum := include_str "../../fixtures/inference_search/minimum-result.json"
private def selectedMinimum : Request :=
  ⟨refMinimumRegistration, refOptimizationCandidate, refGapEstimand,
    refSearchMethod, outputType,
    .optimization refFeasibleClass refObjective .minimize (1 / 4)⟩
private def profileMinimum : SearchResult :=
  ⟨refMinimumTermination, ⟨refMinimumNumeric, (1 / 20), (1 / 20)⟩,
    (some ⟨refMinimumGlobal, (1 / 20), (1 / 20)⟩), none, .met⟩
private def requestMinimum := checkedRequest requestTextMinimum selectedMinimum (by decide +kernel) (by decide +kernel)
private def resultMinimum := checkedResult requestMinimum resultTextMinimum (.search profileMinimum)
  (by decide +kernel) (by decide +kernel)

private def requestTextMaximum := include_str "../../fixtures/inference_search/maximum-request.json"
private def resultTextMaximum := include_str "../../fixtures/inference_search/maximum-result.json"
private def selectedMaximum : Request :=
  ⟨refMaximumRegistration, refOptimizationCandidate, refGapEstimand,
    refSearchMethod, outputType,
    .optimization refFeasibleClass refObjective .maximize (1 / 4)⟩
private def profileMaximum : SearchResult :=
  ⟨refMaximumTermination, ⟨refMaximumNumeric, (-4), (0)⟩,
    (some ⟨refMaximumGlobal, (-4), (0)⟩), none, .met⟩
private def requestMaximum := checkedRequest requestTextMaximum selectedMaximum (by decide +kernel) (by decide +kernel)
private def resultMaximum := checkedResult requestMaximum resultTextMaximum (.search profileMaximum)
  (by decide +kernel) (by decide +kernel)

private def requestTextImproved := include_str "../../fixtures/inference_search/improved-request.json"
private def resultTextImproved := include_str "../../fixtures/inference_search/improved-result.json"
private def selectedImproved : Request :=
  ⟨refImprovedRegistration, refOptimizationCandidate, refGapEstimand,
    refSearchMethod, outputType,
    .optimization refFeasibleClass refObjective .minimize (1 / 4)⟩
private def profileImproved : SearchResult :=
  ⟨refImprovedTermination, ⟨refImprovedNumeric, (4), (0)⟩,
    none, (some ⟨refImprovedPeer, (0), (0)⟩), .adverse⟩
private def requestImproved := checkedRequest requestTextImproved selectedImproved (by decide +kernel) (by decide +kernel)
private def resultImproved := checkedResult requestImproved resultTextImproved (.search profileImproved)
  (by decide +kernel) (by decide +kernel)

private def requestTextUnfinished := include_str "../../fixtures/inference_search/unfinished-request.json"
private def resultTextUnfinished := include_str "../../fixtures/inference_search/unfinished-result.json"
private def selectedUnfinished : Request :=
  ⟨refUnfinishedRegistration, refOptimizationCandidate, refGapEstimand,
    refSearchMethod, outputType,
    .optimization refFeasibleClass refObjective .minimize (1 / 4)⟩
private def profileUnfinished : SearchResult :=
  ⟨refUnfinishedTermination, ⟨refUnfinishedNumeric, (1), (0)⟩,
    none, none, .unresolved⟩
private def requestUnfinished := checkedRequest requestTextUnfinished selectedUnfinished (by decide +kernel) (by decide +kernel)
private def resultUnfinished := checkedResult requestUnfinished resultTextUnfinished (.search profileUnfinished)
  (by decide +kernel) (by decide +kernel)

private def requestTextStreamFixed := include_str "../../fixtures/inference_search/stream-fixed-request.json"
private def resultTextStreamFixed := include_str "../../fixtures/inference_search/stream-fixed-result.json"
private def selectedStreamFixed : Request :=
  ⟨refStreamFixedRegistration, refCandidate, refEstimand,
    refMethod, outputType,
    .streaming refLaw refStreamWindow (.stationary refWindowStationary) (.fixed refFixedRule)⟩
private def profileStreamFixed : WindowResult :=
  ⟨refStreamWindow, refWindowClock, 20, 3, 3, refStreamFixedProgramTrace,
    (.fixed refFixedRule), ⟨(1 / 80), (77 / 80)⟩, (some refSlot1), (3 / 20)⟩
private def requestStreamFixed := checkedRequest requestTextStreamFixed selectedStreamFixed (by decide +kernel) (by decide +kernel)
private def resultStreamFixed := checkedResult requestStreamFixed resultTextStreamFixed (.stream profileStreamFixed)
  (by decide +kernel) (by decide +kernel)

private def requestTextStreamStopped := include_str "../../fixtures/inference_search/stream-stopped-request.json"
private def resultTextStreamStopped := include_str "../../fixtures/inference_search/stream-stopped-result.json"
private def selectedStreamStopped : Request :=
  ⟨refStreamStoppedRegistration, refCandidate, refEstimand,
    refMethod, outputType,
    .streaming refLaw refStreamWindow (.varying refWindowVarying) (.registered refFiltration refRegisteredRule refTimeUniform)⟩
private def profileStreamStopped : WindowResult :=
  ⟨refStreamWindow, refWindowClock, 14, 2, 3, refStoppedTrace,
    (.registered refFiltration refRegisteredRule refTimeUniform), ⟨(1 / 80), (79 / 80)⟩, (some refSlot1), (3 / 20)⟩
private def requestStreamStopped := checkedRequest requestTextStreamStopped selectedStreamStopped (by decide +kernel) (by decide +kernel)
private def resultStreamStopped := checkedResult requestStreamStopped resultTextStreamStopped (.stream profileStreamStopped)
  (by decide +kernel) (by decide +kernel)

private def requestTextStreamDeclined := include_str "../../fixtures/inference_search/stream-declined-request.json"
private def resultTextStreamDeclined := include_str "../../fixtures/inference_search/stream-declined-result.json"
private def selectedStreamDeclined : Request :=
  ⟨refStreamDeclinedRegistration, refCandidate, refEstimand,
    refMethod, outputType,
    .streaming refLaw refStreamWindow (.varying refWindowVarying) (.registered refFiltration refRegisteredRule refTimeUniform)⟩
private def profileStreamDeclined : WindowResult :=
  ⟨refStreamWindow, refWindowClock, 14, 2, 3, refStreamDeclinedProgramTrace,
    (.registered refFiltration refRegisteredRule refTimeUniform), ⟨(1 / 80), (79 / 80)⟩, none, (3 / 20)⟩
private def requestStreamDeclined := checkedRequest requestTextStreamDeclined selectedStreamDeclined (by decide +kernel) (by decide +kernel)
private def resultStreamDeclined := checkedResult requestStreamDeclined resultTextStreamDeclined (.stream profileStreamDeclined)
  (by decide +kernel) (by decide +kernel)

private def replaySelected (request result : String) : Except Failure Profile := do
  let selected ← replayRequest (raw request) limits
  let checked ← replay selected (raw result)
  return checked.packet.profile
#guard (replaySelected requestTextMinimum resultTextMinimum).toOption == some (.search profileMinimum)
#guard (replaySelected requestTextMaximum resultTextMaximum).toOption == some (.search profileMaximum)
#guard (replaySelected requestTextImproved resultTextImproved).toOption == some (.search profileImproved)
#guard (replaySelected requestTextUnfinished resultTextUnfinished).toOption == some (.search profileUnfinished)
#guard (replaySelected requestTextStreamFixed resultTextStreamFixed).toOption == some (.stream profileStreamFixed)
#guard (replaySelected requestTextStreamStopped resultTextStreamStopped).toOption == some (.stream profileStreamStopped)
#guard (replaySelected requestTextStreamDeclined resultTextStreamDeclined).toOption == some (.stream profileStreamDeclined)

open GeoLean.Statistics.InferenceTarget (Direction WindowEvolution)
open GeoLean.Statistics.OptimizationTarget (Plan Evaluation GlobalBound)

private def feasible : Set ℝ := {0, 1, 2}

private def optimization (selected : Request) (direction : Direction)
    (scope : selected.target = .optimization refFeasibleClass refObjective direction (1 / 4)) : Plan ℝ selected :=
  ⟨refFeasibleClass, refObjective, direction, 1 / 4, by norm_num, scope, feasible, fun x => x ^ 2⟩

private def minimumPlan := optimization selectedMinimum .minimize rfl
private def maximumPlan := optimization selectedMaximum .maximize rfl
private def improvedPlan := optimization selectedImproved .minimize rfl
private def unfinishedPlan := optimization selectedUnfinished .minimize rfl

private noncomputable def minimumCandidate : Evaluation minimumPlan :=
  ⟨refMinimumNumeric, 0, by simp [minimumPlan, optimization, feasible], 1 / 20, 1 / 20, by
    norm_num [minimumPlan, optimization, Plan.score]⟩

private def minimumGlobal : GlobalBound minimumPlan :=
  ⟨refMinimumGlobal, 1 / 20, 1 / 20, by norm_num, by
    intro point _
    norm_num [minimumPlan, optimization, Plan.score]
    exact sq_nonneg point⟩

private noncomputable def maximumCandidate : Evaluation maximumPlan :=
  ⟨refMaximumNumeric, 2, by simp [maximumPlan, optimization, feasible], -4, 0, by
    norm_num [maximumPlan, optimization, Plan.score]⟩

private def maximumGlobal : GlobalBound maximumPlan :=
  ⟨refMaximumGlobal, -4, 0, by norm_num, by
    intro point allowed
    have selected : point = 0 ∨ point = 1 ∨ point = 2 := by simpa [maximumPlan, optimization, feasible] using allowed
    rcases selected with rfl | rfl | rfl <;> norm_num [maximumPlan, optimization, Plan.score]⟩

private noncomputable def improvedCandidate : Evaluation improvedPlan :=
  ⟨refImprovedNumeric, 2, by simp [improvedPlan, optimization, feasible], 4, 0, by
    norm_num [improvedPlan, optimization, Plan.score]⟩

private noncomputable def improvedPeer : Evaluation improvedPlan :=
  ⟨refImprovedPeer, 0, by simp [improvedPlan, optimization, feasible], 0, 0, by
    norm_num [improvedPlan, optimization, Plan.score]⟩

private noncomputable def unfinishedCandidate : Evaluation unfinishedPlan :=
  ⟨refUnfinishedNumeric, 1, by simp [unfinishedPlan, optimization, feasible], 1, 0, by
    norm_num [unfinishedPlan, optimization, Plan.score]⟩

private noncomputable def minimumReport : OptimizationTarget.Report minimumPlan :=
  ⟨refMinimumTermination, minimumCandidate, some minimumGlobal, none⟩
private noncomputable def maximumReport : OptimizationTarget.Report maximumPlan :=
  ⟨refMaximumTermination, maximumCandidate, some maximumGlobal, none⟩
private noncomputable def improvedReport : OptimizationTarget.Report improvedPlan :=
  ⟨refImprovedTermination, improvedCandidate, none, some improvedPeer⟩
private noncomputable def unfinishedReport : OptimizationTarget.Report unfinishedPlan :=
  ⟨refUnfinishedTermination, unfinishedCandidate, none, none⟩

theorem signed_search_originals_keep_met_adverse_and_unresolved_meaning :
    profileMinimum.verdict.Holds minimumReport ∧ profileMaximum.verdict.Holds maximumReport ∧
    profileImproved.verdict.Holds improvedReport ∧ profileUnfinished.verdict.Holds unfinishedReport :=
  ⟨(replayed_optimization resultMinimum rfl minimumReport (by decide +kernel)).2,
    (replayed_optimization resultMaximum rfl maximumReport (by decide +kernel)).2,
    (replayed_optimization resultImproved rfl improvedReport (by decide +kernel)).2,
    (replayed_optimization resultUnfinished rfl unfinishedReport (by decide +kernel)).2⟩

theorem unsupported_search_cannot_supply_a_favorable_gap :
    ¬ unfinishedReport.GlobalPass ∧ ¬ unfinishedReport.PeerFails := by
  exact ⟨id, id⟩

private def window : StreamingTarget.Window := ⟨refStreamWindow, refWindowClock, 3, 25, 3⟩

private def fixedProgramRequest := include_str "../../fixtures/inference_search/stream-fixed-program-request.json"
private def fixedProgramTrace := include_str "../../fixtures/inference_search/stream-fixed-program-trace.json"
private def fixedProgramReport := include_str "../../fixtures/inference_search/stream-fixed-program-report.json"

private def stoppedProgramRequest := include_str "../../fixtures/statistical_program/stopped-request.json"
private def stoppedProgramTrace := include_str "../../fixtures/statistical_program/stopped-trace.json"
private def stoppedProgramReport := include_str "../../fixtures/statistical_program/stopped-report.json"

private def declinedProgramRequest := include_str "../../fixtures/inference_search/stream-declined-program-request.json"
private def declinedProgramTrace := include_str "../../fixtures/inference_search/stream-declined-program-trace.json"
private def declinedProgramReport := include_str "../../fixtures/inference_search/stream-declined-program-report.json"

private def fixedStreamingProgram : SourceIndex :=
  ⟨"sha256:2bbfc205ec0c09f35648d42421c5a0a1b36bcdfd976b4c18c4ac8589d9ffdf8f", 624⟩

open GeoLeanExamples.StatisticalProgramTraces

private def fixedStreamingDeclaration : StatisticalProgram.Declaration :=
  { fixedDeclaration with originals :=
    { fixedDeclaration.originals with program := fixedStreamingProgram, kind := .sequentialEvaluation } }

private def fixedStreamingTrace : StatisticalProgram.Trace :=
  { fixedTrace with originals := fixedStreamingDeclaration.originals }

private def declinedStreamingTrace : StatisticalProgram.Trace := { stoppedTrace with issuedSlot := none }

private def originalFixed :
    StatisticalProgramReplay.OriginalCertificate (raw fixedProgramRequest) (raw fixedProgramTrace)
      (raw fixedProgramReport) limits where
  requested := ⟨fixedStreamingDeclaration, profileStreamFixed.trace, risk⟩
  trace := fixedStreamingTrace
  report := { fixedReport with trace := profileStreamFixed.trace }
  original_request := by decide +kernel
  original_trace := by decide +kernel
  original_report := by decide +kernel
  trace_size := by decide +kernel
  trace_reference := rfl
  declaration_valid := by decide +kernel
  trace_valid := by decide +kernel
  risk_valid := by decide +kernel
  same_law := rfl
  band_exact := by decide +kernel
  retained_exact := rfl
  risk_exact := by decide +kernel

private def originalStopped :
    StatisticalProgramReplay.OriginalCertificate (raw stoppedProgramRequest) (raw stoppedProgramTrace)
      (raw stoppedProgramReport) limits where
  requested := stoppedRequest
  trace := stoppedTrace
  report := stoppedReport
  original_request := by decide +kernel
  original_trace := by decide +kernel
  original_report := by decide +kernel
  trace_size := by decide +kernel
  trace_reference := rfl
  declaration_valid := by decide +kernel
  trace_valid := by decide +kernel
  risk_valid := by decide +kernel
  same_law := rfl
  band_exact := by decide +kernel
  retained_exact := rfl
  risk_exact := by decide +kernel

private def originalDeclined :
    StatisticalProgramReplay.OriginalCertificate (raw declinedProgramRequest) (raw declinedProgramTrace)
      (raw declinedProgramReport) limits where
  requested := { stoppedRequest with trace := profileStreamDeclined.trace }
  trace := declinedStreamingTrace
  report := { stoppedReport with trace := profileStreamDeclined.trace }
  original_request := by decide +kernel
  original_trace := by decide +kernel
  original_report := by decide +kernel
  trace_size := by decide +kernel
  trace_reference := rfl
  declaration_valid := by decide +kernel
  trace_valid := by decide +kernel
  risk_valid := by decide +kernel
  same_law := rfl
  band_exact := by decide +kernel
  retained_exact := rfl
  risk_exact := by decide +kernel

private def runFixed : StreamingTarget.Run selectedStreamFixed where
  window := window
  evolution := .stationary refWindowStationary
  requestBytes := raw fixedProgramRequest
  traceBytes := raw fixedProgramTrace
  reportBytes := raw fixedProgramReport
  limits := limits
  original := originalFixed
  exact_target := by decide +kernel
  candidate_exact := by decide +kernel
  estimand_exact := by decide +kernel
  method_exact := by decide +kernel
  output_exact := by decide +kernel
  sequential_program := by decide +kernel
  window_order := by decide
  preregistered := by decide +kernel
  cutoff_in_window := by decide +kernel
  capacity := by decide +kernel
  opened_in_window := by decide +kernel

private def runStopped : StreamingTarget.Run selectedStreamStopped where
  window := window
  evolution := .varying refWindowVarying
  requestBytes := raw stoppedProgramRequest
  traceBytes := raw stoppedProgramTrace
  reportBytes := raw stoppedProgramReport
  limits := limits
  original := originalStopped
  exact_target := by decide +kernel
  candidate_exact := by decide +kernel
  estimand_exact := by decide +kernel
  method_exact := by decide +kernel
  output_exact := by decide +kernel
  sequential_program := by decide +kernel
  window_order := by decide
  preregistered := by decide +kernel
  cutoff_in_window := by decide +kernel
  capacity := by decide +kernel
  opened_in_window := by decide +kernel

private def runDeclined : StreamingTarget.Run selectedStreamDeclined where
  window := window
  evolution := .varying refWindowVarying
  requestBytes := raw declinedProgramRequest
  traceBytes := raw declinedProgramTrace
  reportBytes := raw declinedProgramReport
  limits := limits
  original := originalDeclined
  exact_target := by decide +kernel
  candidate_exact := by decide +kernel
  estimand_exact := by decide +kernel
  method_exact := by decide +kernel
  output_exact := by decide +kernel
  sequential_program := by decide +kernel
  window_order := by decide
  preregistered := by decide +kernel
  cutoff_in_window := by decide +kernel
  capacity := by decide +kernel
  opened_in_window := by decide +kernel

private noncomputable def process {selected : Request} (run : StreamingTarget.Run selected)
    (filtration : SourceIndex) (center : ℕ → ℝ)
    (stationary : ∀ warrant, run.evolution = .stationary warrant → ∀ time, center time = center 0) :
    StreamingTarget.Process I run where
  lawOriginal := run.original.requested.declaration.originals.law
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  filtrationOriginal := filtration
  filtration := ⊤
  interval := fun _ _ => ((run.original.report.band.lower : ℝ), (run.original.report.band.upper : ℝ))
  target := center
  stationary := stationary

private noncomputable def stagedTarget (time : ℕ) : ℝ := if time = 0 then 1 / 4 else 1 / 2

private noncomputable def fixedProcess : StreamingTarget.Process I runFixed :=
  process runFixed refFixedRule (fun _ => 1 / 2) (fun _ _ _ => rfl)

private noncomputable def stoppedProcess : StreamingTarget.Process I runStopped :=
  process runStopped refFiltration stagedTarget (by intro _ impossible; cases impossible)

private noncomputable def chosenWorld : I := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩
private noncomputable def stop (world : I) : ℕ := if (world : ℝ) ≤ 1 / 2 then 1 else 2

private theorem routineStopping : IsStoppingTime stoppedProcess.filtration stop := by
  intro index
  change MeasurableSet {world : I | stop world ≤ index}
  have measured : Measurable stop := by
    unfold stop
    exact measurable_const.piecewise (measurableSet_le measurable_subtype_coe measurable_const) measurable_const
  exact measurableSet_le measured measurable_const

private theorem noFixedMiss (time : ℕ) (world : I) : ¬ fixedProcess.misses time world := by
  have band : runFixed.original.report.band = ⟨1 / 80, 77 / 80⟩ := by decide +kernel
  change ¬ ¬ ((runFixed.original.report.band.lower : ℝ) ≤ 1 / 2 ∧
    (1 / 2 : ℝ) ≤ (runFixed.original.report.band.upper : ℝ))
  rw [band]
  norm_num

private theorem noStoppedMiss (time : ℕ) (world : I) : ¬ stoppedProcess.misses time world := by
  have band : runStopped.original.report.band = ⟨1 / 80, 79 / 80⟩ := by decide +kernel
  change ¬ ¬ ((runStopped.original.report.band.lower : ℝ) ≤ stagedTarget time ∧
    stagedTarget time ≤ (runStopped.original.report.band.upper : ℝ))
  rw [band]
  unfold stagedTarget
  split <;> norm_num

private noncomputable def fixed : StreamingTarget.Fixed fixedProcess where
  originalRule := refFixedRule
  exact_rule := by decide +kernel
  time := 2
  world := chosenWorld
  observation := ⟨by decide +kernel, by decide +kernel, rfl⟩
  coverage := by
    refine ⟨?_⟩
    have empty : {world | fixedProcess.misses 2 world} = ∅ := by
      ext world
      simp [noFixedMiss]
    rw [empty, measureReal_empty]
    have risk : runFixed.original.report.conditionalRiskUpper = 3 / 20 := by decide +kernel
    norm_num [risk]

private noncomputable def registered : StreamingTarget.Registered stoppedProcess where
  rule := refRegisteredRule
  timeUniformWarrant := refTimeUniform
  exact_rule := by decide +kernel
  time := stop
  lawful := routineStopping
  horizon := by
    intro world
    change stop world < 3
    unfold stop
    split <;> decide
  observedWorld := chosenWorld
  observation := by
    refine ⟨?_, by decide +kernel, rfl⟩
    have count : runStopped.original.trace.attempted = 2 := by decide +kernel
    norm_num [stop, chosenWorld, count]
  coverage := by
    refine ⟨?_⟩
    have empty : {world | ∃ time < runStopped.window.maximumAttempts, stoppedProcess.misses time world} = ∅ := by
      ext world
      simp [noStoppedMiss]
    rw [empty, measureReal_empty]
    have risk : runStopped.original.report.conditionalRiskUpper = 3 / 20 := by decide +kernel
    norm_num [risk]

theorem streaming_originals_keep_fixed_and_stopped_window_evidence :
    profileStreamFixed.cutoff = 20 ∧ profileStreamStopped.attempted = 2 ∧
    Risk.Bound UniformUnit.law {world | stoppedProcess.misses (stop world) world} (3 / 20) := by
  have fixedResult := replayed_streaming_fixed resultStreamFixed rfl
    (by decide +kernel : profileStreamFixed = WindowResult.fromRun runFixed) fixed
  have stoppedResult := replayed_streaming_stopped resultStreamStopped rfl
    (by decide +kernel : profileStreamStopped = WindowResult.fromRun runStopped) registered
  have cutoff : runFixed.original.trace.decisionAt = 20 := by decide +kernel
  refine ⟨fixedResult.2.1.trans cutoff, rfl, ?_⟩
  have risk := stoppedResult.2.2
  norm_num [profileStreamStopped, registered, stoppedProcess, process] at risk
  exact risk

theorem nonstationary_stream_and_declined_issuance_keep_distinct_authority :
    stoppedProcess.target 0 ≠ stoppedProcess.target 1 ∧ runDeclined.original.trace.issuedSlot = none := by
  have declined := replayed_stream_without_issuance resultStreamDeclined rfl
    (by decide +kernel : profileStreamDeclined = WindowResult.fromRun runDeclined) rfl
  refine ⟨?_, declined.2⟩
  norm_num [stoppedProcess, process, stagedTarget]

private def refusal (tested : Except Failure α) : Option Failure :=
  match tested with
  | .ok _ => none
  | .error reason => some reason

private def nativeCheck (requestText resultText : String) (profile : Profile) : Except Failure Unit := do
  let request ← replayRequest (raw requestText) limits
  let observed ← replay request (raw resultText)
  let _ ← observed.bindProfile profile
  return ()

private def pin (source : SourceIndex) : String :=
  r#"{"bytes":"# ++ toString source.bytes ++ r#","sha256":""# ++ source.digest ++ "\"}"

#guard (nativeCheck requestTextStreamStopped resultTextStreamStopped (.stream profileStreamStopped)).toOption == some ()
#guard refusal (replaySelected requestTextUnfinished (resultTextUnfinished.replace "\"unresolved\"" "\"met\""))
  == some .resultProfileMismatch
#guard refusal (replaySelected requestTextImproved (resultTextImproved.replace "\"adverse\"" "\"met\""))
  == some .resultProfileMismatch
#guard refusal (replaySelected requestTextMinimum (resultTextMinimum.replace "\"search_error\":\"1/20\""
  "\"search_error\":\"-1/20\"")) == some .resultRejected
#guard refusal (replaySelected requestTextMaximum (resultTextMaximum.replace "\"maximize\"" "\"minimize\""))
  == some .resultRequestMismatch
#guard refusal (nativeCheck requestTextMinimum (resultTextMinimum.replace (pin refMinimumGlobal) (pin refMaximumGlobal))
  (.search profileMinimum)) == some .nativeProfileMismatch
#guard refusal (replaySelected requestTextStreamStopped resultTextStreamFixed) == some .resultRequestMismatch
#guard refusal (nativeCheck requestTextStreamStopped (resultTextStreamStopped.replace "\"cutoff\":14"
  "\"cutoff\":15") (.stream profileStreamStopped)) == some .nativeProfileMismatch
#guard refusal (nativeCheck requestTextStreamStopped (resultTextStreamStopped.replace (pin refWindowClock) (pin refFixedRule))
  (.stream profileStreamStopped)) == some .nativeProfileMismatch
#guard refusal (nativeCheck requestTextStreamStopped (resultTextStreamStopped.replace "\"attempted\":2"
  "\"attempted\":3") (.stream profileStreamStopped)) == some .nativeProfileMismatch
#guard refusal (replaySelected requestTextStreamStopped (resultTextStreamStopped.replace "\"retained\":3" "\"retained\":1"))
  == some .resultRejected
#guard refusal (replaySelected requestTextStreamStopped (resultTextStreamStopped.replace "\"varying\"" "\"stationary\""))
  == some .resultRequestMismatch
#guard refusal (nativeCheck requestTextStreamDeclined (resultTextStreamDeclined.replace "\"issued_slot\":null"
  ("\"issued_slot\":" ++ pin refSlot1)) (.stream profileStreamDeclined)) == some .nativeProfileMismatch

#print axioms signed_search_originals_keep_met_adverse_and_unresolved_meaning
#print axioms unsupported_search_cannot_supply_a_favorable_gap
#print axioms streaming_originals_keep_fixed_and_stopped_window_evidence
#print axioms nonstationary_stream_and_declined_issuance_keep_distinct_authority

end GeoLean.InferenceSearchSourceFixture
