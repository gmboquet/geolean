import GeoLean.Statistics.InferenceEvidenceSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.InferenceEvidenceSourceFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request)
open GeoLean.Statistics.InferenceTargetSource
open GeoLean.Statistics.InferenceEvidenceSource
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

private def refAdverseCharter : SourceIndex :=
  ⟨"sha256:67b6048f900837294d67a4d774331dcbe86d06d24655bc0e02a2bd974bf06f06", 211⟩
private def refAdverseCoverage : SourceIndex :=
  ⟨"sha256:8b1300a95ac8ac74564e505359a2eca061ca6a1fa1816af909142d637fb5befd", 421⟩
private def refAdverseRegistration : SourceIndex :=
  ⟨"sha256:1e526e3a41926ebf6c50a1d58ed8519ab4069c76d0f6b434ee2b93604c8d275e", 782⟩
private def refCalibrationRow : SourceIndex :=
  ⟨"sha256:0c425df3a364ffe97885f659da7bb949b49a6e9538ad6251e05f1d3ea54b740a", 58⟩
private def refCandidate : SourceIndex :=
  ⟨"sha256:fe6b94b2bd6755ebcb1d2d6033e0a9140b35f5510b7bdb516c0c05ecc85f18ba", 100⟩
private def refEffectEstimand : SourceIndex :=
  ⟨"sha256:777995e644ddaeab58d0ea455bcb29f13f8a171d2be45b747ed4776716ea6306", 76⟩
private def refEquivalentCharter : SourceIndex :=
  ⟨"sha256:4f55f0d241f7c4264094c0b7d2c95e5bb2c5c488e400e76ba849184c59a934ff", 214⟩
private def refEquivalentCoverage : SourceIndex :=
  ⟨"sha256:0e7a551f32142e7a1ef5b600b066fd94f696c98d86cf2801b053e87e691212d6", 425⟩
private def refEquivalentRegistration : SourceIndex :=
  ⟨"sha256:d7b8cc8e460e4c310da1e0c3dda4a599772cbcac9ddea440a526d3333898f8e5", 785⟩
private def refEvaluationMethod : SourceIndex :=
  ⟨"sha256:022db2e563d6351dd7a15607fc1c507149523221598f9d9a6895005c5e0243b2", 426⟩
private def refEvaluationPopulation : SourceIndex :=
  ⟨"sha256:163eacdd11139c6c50fd7e5fe70cefd0fd8a49d620a3a9286968b3536e4049b1", 192⟩
private def refExperimentLaw : SourceIndex :=
  ⟨"sha256:1eba637ff3bddc0633500c1e1dc54c8288cfd94619a7c0512786503623f9d388", 76⟩
private def refExperimentMethod : SourceIndex :=
  ⟨"sha256:89f0e2ac3ce558c018433072cf7cec5b4820e58394b7453c5cef2f8e277f59d9", 73⟩
private def refExperimentPopulation : SourceIndex :=
  ⟨"sha256:f1b022db985242f3b66c4a22a63cbd298cfbed8862d6f7481937d4908111145f", 175⟩
private def refFittingRow : SourceIndex :=
  ⟨"sha256:d25d5dd61fd7d152a282a29db04faf4e2d389694afc919ff16e2f6dda74dc5d4", 46⟩
private def refHeldOutRow : SourceIndex :=
  ⟨"sha256:cba9c9e217164f32497ee6880a3c6f4bd6c2e9d2e675b12d11ff44eefc9e4e15", 85⟩
private def refLaw : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩
private def refLeftTail : SourceIndex :=
  ⟨"sha256:c5a56709ea5f78d2f28c6f918a18ae537e06f0ae0b1b425c200556de8621608f", 37⟩
private def refLeftTailWarrant : SourceIndex :=
  ⟨"sha256:328379500b82c0d46a0a3225db3566667c1d4a63789c06618c9ee62ba9216566", 67⟩
private def refLoss : SourceIndex :=
  ⟨"sha256:42746f26cbb1e38e07f6ff8305839306432f414823c1f4918d82f975c2551558", 79⟩
private def refNullCharter : SourceIndex :=
  ⟨"sha256:c3783a331a61902f8cd2c9dbcbd9c2b1eb99ee263963b697a262d9d073cccba7", 192⟩
private def refNullCoverage : SourceIndex :=
  ⟨"sha256:863ba74ea344a39f0d4593d9925afda19e89fd7ffb176918f7c638b1fec0fa51", 419⟩
private def refNullRegistration : SourceIndex :=
  ⟨"sha256:ccfd065d7d5173ff8a136bc699e01f69d0a638a04b555656ae3f7c7f101b0ea9", 763⟩
private def refObservationEstimand : SourceIndex :=
  ⟨"sha256:4707d048b3906f2f14e93c94a6aab7505110143024bfad80d5959beca8d2a78f", 103⟩
private def refObservationMethod : SourceIndex :=
  ⟨"sha256:af79a1fbeb4e7bd9ae2f14ed65b9cea3a7e4e4785ffd920f9cb60ebbbdb76dfa", 73⟩
private def refObservationRegistration : SourceIndex :=
  ⟨"sha256:cc6525ed8116573b36aa69b680bdede62f708556989882f68b41537eb61ccce8", 731⟩
private def refObservationSupport : SourceIndex :=
  ⟨"sha256:ab7bd5f535ae80220e9fe41244a225c409b95dd8c9d219d96163115bc0f1c6fc", 96⟩
private def refObservationalPopulation : SourceIndex :=
  ⟨"sha256:d680565c654ba3dedff611cb4500255c5df0ecfc16a138a7816c232849ad392f", 168⟩
private def refPoolRegistration : SourceIndex :=
  ⟨"sha256:7c900cadf467e19af6cfb3441e5929050ff0062b8d69c20286c936dd27102a53", 762⟩
private def refPooledEstimand : SourceIndex :=
  ⟨"sha256:1b9f040b856178f89cb7d2848cc01e3714596df218dc4c7794629a3af15fe631", 81⟩
private def refPooledMethod : SourceIndex :=
  ⟨"sha256:672987edbd98bdae3af4d07b59a0ca91a2e86a5b1903a15fe72e2b61c7a8a2b7", 468⟩
private def refPoolingAlignment : SourceIndex :=
  ⟨"sha256:9385868520fd73d4037ccf2a77afe9e53fc9ebc52c6b3d03c731b9502fa0e9b4", 218⟩
private def refPredictionRegistration : SourceIndex :=
  ⟨"sha256:ef4449d16506daa818ffda313836c636f5e9a08f39fc06a4699c8dd3556c7049", 840⟩
private def refPredictiveEstimand : SourceIndex :=
  ⟨"sha256:bc1abcc833d4adb595f652135c56181fdc1cd8a06d46aa6d1930af9daa1e8d22", 114⟩
private def refPredictor : SourceIndex :=
  ⟨"sha256:f5fa4e6ea2d089ae8c822dfcfd385a16942bef2d04b8bf0194e9e97658a9564a", 79⟩
private def refRecordLaw : SourceIndex :=
  ⟨"sha256:6aaea4f69d10764d83407f4b62a394f971d5a731bd304e2967d9faaf691f0bf3", 47⟩
private def refSharedGenealogy : SourceIndex :=
  ⟨"sha256:cad9ba9e0dcb954d2fef8433786667bef1243b785375360de606ed429e24dc2a", 181⟩
private def refStudy1 : SourceIndex :=
  ⟨"sha256:a12aa8584937fb66ec8359b20f64ece1a9a1b72d3d2443608ffd7ca739990db2", 444⟩
private def refStudy1Estimand : SourceIndex :=
  ⟨"sha256:7fa6220852ec8fb1c26b55ee66e9f53a19f23747a7f40088f313702babe2fae3", 85⟩
private def refStudy1Finding : SourceIndex :=
  ⟨"sha256:e3afa3ec586faf4a70cb4812932cb18c2e4d7d3d09bbe67d374e528624688f11", 283⟩
private def refStudy2 : SourceIndex :=
  ⟨"sha256:92b6486477c5ca997bcbccf3c6f1147dbd6670144aad3ea366419540d45b96a9", 445⟩
private def refStudy2Estimand : SourceIndex :=
  ⟨"sha256:54f0455886e073865183613f1c77d0534d3d8aa9c01bde6e3c89d5950bdcd1c7", 85⟩
private def refStudy2Finding : SourceIndex :=
  ⟨"sha256:79e81c344fa5eb413ae809de7838ac8731c94052602be0e214a9a447c1e0eff1", 283⟩
private def refStudy3 : SourceIndex :=
  ⟨"sha256:a937ab404083478168f101ab3841b83b25772be11594fa22b0b854f3848dacfa", 444⟩
private def refStudy3Estimand : SourceIndex :=
  ⟨"sha256:811ed78e1a1f762a49f561d9a400af9d3f321758813786bc6875de9957f6f191", 85⟩
private def refStudyRoster : SourceIndex :=
  ⟨"sha256:db93fb399951e8468c5c15fe261f58316d3035914e5946a2445e3cd458602b77", 471⟩
private def refUnresolvedCharter : SourceIndex :=
  ⟨"sha256:205aa7226b18f770c9dac89f0f7c37efca6d439b77dd6e00b1b0c8f3e798ac1c", 214⟩
private def refUnresolvedCoverage : SourceIndex :=
  ⟨"sha256:9d946f4605e63b0b73f0f41dae089fa09c4568c33b8bcc8474221efb22dd0273", 425⟩
private def refUnresolvedRegistration : SourceIndex :=
  ⟨"sha256:66fde962b8c9a18f7ecff2d8cccce6c3a6973094e2deea944ed1610c8750ed02", 785⟩

private def requestTextObservation := include_str "../../fixtures/inference_evidence/observation-request.json"
private def resultTextObservation := include_str "../../fixtures/inference_evidence/observation-result.json"
private def selectedObservation : Request :=
  ⟨refObservationRegistration, refCandidate, refObservationEstimand,
    refObservationMethod, outputType,
    .observational refRecordLaw refObservationalPopulation refObservationSupport⟩
private def profileObservation : Observed :=
  ⟨refObservationalPopulation, refObservationSupport, ⟨(1 / 4), (1 / 4)⟩⟩
private def requestObservation := checkedRequest requestTextObservation selectedObservation (by decide +kernel) (by decide +kernel)
private def resultObservation := checkedResult requestObservation resultTextObservation (.observed profileObservation)
  (by decide +kernel) (by decide +kernel)

private def requestTextPrediction := include_str "../../fixtures/inference_evidence/prediction-request.json"
private def resultTextPrediction := include_str "../../fixtures/inference_evidence/prediction-result.json"
private def selectedPrediction : Request :=
  ⟨refPredictionRegistration, refCandidate, refPredictiveEstimand,
    refEvaluationMethod, outputType,
    .learned refRecordLaw refPredictor refEvaluationPopulation refLoss⟩
private def profilePrediction : Predicted :=
  ⟨refEvaluationPopulation, refPredictor, refLoss, [refHeldOutRow], ⟨(1 / 4), (1 / 4)⟩⟩
private def requestPrediction := checkedRequest requestTextPrediction selectedPrediction (by decide +kernel) (by decide +kernel)
private def resultPrediction := checkedResult requestPrediction resultTextPrediction (.predicted profilePrediction)
  (by decide +kernel) (by decide +kernel)

private def requestTextPool := include_str "../../fixtures/inference_evidence/pool-request.json"
private def resultTextPool := include_str "../../fixtures/inference_evidence/pool-result.json"
private def selectedPool : Request :=
  ⟨refPoolRegistration, refCandidate, refPooledEstimand,
    refPooledMethod, outputType,
    .metaAnalysis refStudyRoster refLaw (.transported refPoolingAlignment)⟩
private def profilePool : Pooled :=
  ⟨refStudyRoster, refLaw,
    [⟨refStudy1, refSharedGenealogy, (some refStudy1Finding), (some refLeftTail)⟩,
    ⟨refStudy2, refSharedGenealogy, (some refStudy2Finding), (some refLeftTail)⟩,
    ⟨refStudy3, refSharedGenealogy, none, none⟩],
    ⟨(1 / 80), (79 / 80)⟩, (1 / 20)⟩
private def requestPool := checkedRequest requestTextPool selectedPool (by decide +kernel) (by decide +kernel)
private def resultPool := checkedResult requestPool resultTextPool (.pooled profilePool)
  (by decide +kernel) (by decide +kernel)

private def requestTextNull := include_str "../../fixtures/inference_evidence/null-request.json"
private def resultTextNull := include_str "../../fixtures/inference_evidence/null-result.json"
private def selectedNull : Request :=
  ⟨refNullRegistration, refCandidate, refEffectEstimand,
    refExperimentMethod, outputType,
    .hypothesis refExperimentLaw refExperimentPopulation refNullCharter (.pointNull (0))⟩
private def profileNull : Tested :=
  ⟨refNullCharter, refNullCoverage, ⟨(-1), (1)⟩, .nullUnresolved, (0)⟩
private def requestNull := checkedRequest requestTextNull selectedNull (by decide +kernel) (by decide +kernel)
private def resultNull := checkedResult requestNull resultTextNull (.tested profileNull)
  (by decide +kernel) (by decide +kernel)

private def requestTextEquivalent := include_str "../../fixtures/inference_evidence/equivalent-request.json"
private def resultTextEquivalent := include_str "../../fixtures/inference_evidence/equivalent-result.json"
private def selectedEquivalent : Request :=
  ⟨refEquivalentRegistration, refCandidate, refEffectEstimand,
    refExperimentMethod, outputType,
    .hypothesis refExperimentLaw refExperimentPopulation refEquivalentCharter (.equivalence (-1 / 2) (1 / 2))⟩
private def profileEquivalent : Tested :=
  ⟨refEquivalentCharter, refEquivalentCoverage, ⟨(-1 / 4), (1 / 4)⟩, .equivalent, (0)⟩
private def requestEquivalent := checkedRequest requestTextEquivalent selectedEquivalent (by decide +kernel) (by decide +kernel)
private def resultEquivalent := checkedResult requestEquivalent resultTextEquivalent (.tested profileEquivalent)
  (by decide +kernel) (by decide +kernel)

private def requestTextAdverse := include_str "../../fixtures/inference_evidence/adverse-request.json"
private def resultTextAdverse := include_str "../../fixtures/inference_evidence/adverse-result.json"
private def selectedAdverse : Request :=
  ⟨refAdverseRegistration, refCandidate, refEffectEstimand,
    refExperimentMethod, outputType,
    .hypothesis refExperimentLaw refExperimentPopulation refAdverseCharter (.equivalence (-1 / 2) (1 / 2))⟩
private def profileAdverse : Tested :=
  ⟨refAdverseCharter, refAdverseCoverage, ⟨(3 / 4), (1)⟩, .outsideEquivalence, (0)⟩
private def requestAdverse := checkedRequest requestTextAdverse selectedAdverse (by decide +kernel) (by decide +kernel)
private def resultAdverse := checkedResult requestAdverse resultTextAdverse (.tested profileAdverse)
  (by decide +kernel) (by decide +kernel)

private def requestTextUnresolved := include_str "../../fixtures/inference_evidence/unresolved-request.json"
private def resultTextUnresolved := include_str "../../fixtures/inference_evidence/unresolved-result.json"
private def selectedUnresolved : Request :=
  ⟨refUnresolvedRegistration, refCandidate, refEffectEstimand,
    refExperimentMethod, outputType,
    .hypothesis refExperimentLaw refExperimentPopulation refUnresolvedCharter (.equivalence (-1 / 2) (1 / 2))⟩
private def profileUnresolved : Tested :=
  ⟨refUnresolvedCharter, refUnresolvedCoverage, ⟨(-1), (1)⟩, .equivalenceUnresolved, (0)⟩
private def requestUnresolved := checkedRequest requestTextUnresolved selectedUnresolved (by decide +kernel) (by decide +kernel)
private def resultUnresolved := checkedResult requestUnresolved resultTextUnresolved (.tested profileUnresolved)
  (by decide +kernel) (by decide +kernel)

private def replaySelected (request result : String) : Except Failure Profile := do
  let selected ← replayRequest (raw request) limits
  let checked ← replay selected (raw result)
  return checked.packet.profile
#guard (replaySelected requestTextObservation resultTextObservation).toOption == some (.observed profileObservation)
#guard (replaySelected requestTextPrediction resultTextPrediction).toOption == some (.predicted profilePrediction)
#guard (replaySelected requestTextPool resultTextPool).toOption == some (.pooled profilePool)
#guard (replaySelected requestTextNull resultTextNull).toOption == some (.tested profileNull)
#guard (replaySelected requestTextEquivalent resultTextEquivalent).toOption == some (.tested profileEquivalent)
#guard (replaySelected requestTextAdverse resultTextAdverse).toOption == some (.tested profileAdverse)
#guard (replaySelected requestTextUnresolved resultTextUnresolved).toOption == some (.tested profileUnresolved)

private noncomputable def population (original : SourceIndex) : ObservationalLearnedTarget.Population ℝ where
  lawOriginal := refRecordLaw
  populationOriginal := original
  law := Measure.dirac (1 / 4)
  probability := inferInstance
  support := {1 / 4}
  supported := (ae_dirac_iff (measurableSet_singleton _)).2 (Set.mem_singleton _)

private noncomputable def observation : ObservationalLearnedTarget.Observational ℝ selectedObservation where
  population := population refObservationalPopulation
  measurementSupport := refObservationSupport
  exact_target := rfl
  reading := id
  integrable := integrable_dirac (by simp)

theorem bounded_observation_preserves_its_exact_support :
    profileObservation.band.Contains observation.target ∧ (2 : ℝ) ∉ observation.population.support := by
  refine ⟨(replayed_observational_estimate resultObservation rfl observation ?_).2, ?_⟩
  · intro record admitted
    have equal : record = (1 / 4 : ℝ) := admitted
    simp only [equal]
    norm_num [Band.Contains, profileObservation, observation]
  · norm_num [observation, population]

private noncomputable def predictor : ObservationalLearnedTarget.Learned ℝ ℝ ℝ ℝ selectedPrediction where
  population := population refEvaluationPopulation
  predictorOriginal := refPredictor
  lossOriginal := refLoss
  exact_target := rfl
  features := id
  response := fun _ => 0
  predictor := fun _ => 1 / 2
  loss := fun estimate actual => (estimate - actual) ^ 2
  integrable := by
    letI := (population refEvaluationPopulation).probability
    exact integrable_const _
  partitions := ⟨[refFittingRow], [refCalibrationRow], [refHeldOutRow]⟩
  valid_partitions := by decide +kernel
  observed := [refHeldOutRow]
  observed_unique := by decide +kernel
  observed_held_out := by simp

theorem original_predictive_score_retains_independent_evaluation_roles :
    profilePrediction.band.Contains predictor.risk ∧ refHeldOutRow ∈ predictor.partitions.heldOut ∧
      refHeldOutRow ∉ predictor.partitions.fitting ++ predictor.partitions.calibration := by
  have checked := replayed_predictive_risk resultPrediction rfl predictor rfl (by
    intro record _
    norm_num [Band.Contains, profilePrediction, ObservationalLearnedTarget.Learned.score, predictor])
  exact ⟨checked.2.1, checked.2.2 refHeldOutRow (by simp [profilePrediction])⟩

private def studyOne : MetaAnalysisTarget.Study :=
  ⟨refStudy1, refStudy1Estimand, refSharedGenealogy, refPoolingAlignment, ⟨1, 0⟩, 1 / 4, ⟨0, 1⟩⟩
private def studyTwo : MetaAnalysisTarget.Study :=
  ⟨refStudy2, refStudy2Estimand, refSharedGenealogy, refPoolingAlignment, ⟨-1, 1⟩, 1 / 4, ⟨0, 1⟩⟩
private def studyThree : MetaAnalysisTarget.Study :=
  ⟨refStudy3, refStudy3Estimand, refSharedGenealogy, refPoolingAlignment, ⟨1, 0⟩, 1 / 2, ⟨0, 1⟩⟩

private def poolingPlan : MetaAnalysisTarget.Plan selectedPool where
  rosterOriginal := refStudyRoster
  dependenceLaw := refLaw
  alignment := .transported refPoolingAlignment
  exact_target := rfl
  studies := [studyOne, studyTwo, studyThree]
  nonempty := by decide +kernel
  unique := by decide +kernel
  justified := by decide +kernel
  normalized := by decide +kernel

private def rowOne : MetaAnalysisTarget.Row := ⟨studyOne, .observed refStudy1Finding ⟨1 / 20, 1⟩ refLeftTail⟩
private def rowTwo : MetaAnalysisTarget.Row := ⟨studyTwo, .observed refStudy2Finding ⟨1 / 20, 1⟩ refLeftTail⟩
private def rowThree : MetaAnalysisTarget.Row := ⟨studyThree, .missing⟩

private def pooled : MetaAnalysisTarget.Report poolingPlan where
  rows := [rowOne, rowTwo, rowThree]
  retained := rfl
  ordered := by decide +kernel

private def marginal : DependentRiskSource.Marginal := ⟨refLeftTail, refLeftTailWarrant, 1 / 20⟩
private def pooledRisk : DependentRiskSource.Declaration := ⟨refLaw, [refLeftTail, refLeftTail], [marginal], 1 / 20⟩
private def tailEvent : Set I := {world | (world : ℝ) ≤ 1 / 20}
private def resolve (original : SourceIndex) : Set I := if original = refLeftTail then tailEvent else ∅

private noncomputable def commonLaw : DependentRiskSource.Interpretation (Ω := I) pooledRisk where
  lawOriginal := refLaw
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  event := resolve
  measurable_events := by
    intro source _
    unfold resolve
    split_ifs
    · exact measurableSet_le measurable_subtype_coe measurable_const
    · exact MeasurableSet.empty
  marginals := by
    intro entry enrolled
    have same : entry = marginal := by simpa [pooledRisk] using enrolled
    subst entry
    refine ⟨?_⟩
    have exactMass : UniformUnit.law.real tailEvent = 1 / 20 :=
      UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
    norm_num [marginal, resolve, exactMass]

private theorem supportedObserved (world : I) (safe : world ∉ resolve refLeftTail) :
    (⟨1 / 20, 1⟩ : Band).Contains (world : ℝ) := by
  have lower : ¬ (world : ℝ) ≤ 1 / 20 := by simpa [resolve, tailEvent] using safe
  norm_num only [Band.Contains, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat]
  exact ⟨(lt_of_not_ge lower).le, world.property.2⟩

private noncomputable def pooledMeaning : MetaAnalysisTarget.Interpretation I pooled pooledRisk where
  exact_law := rfl
  exact_uses := rfl
  law := commonLaw
  studyValue := fun _ world => (world : ℝ)
  target := fun world => pooled.pooledValue (fun _ => (world : ℝ))
  aligned_target := fun _ => rfl
  enclosure := by
    intro row enrolled world safe
    change row ∈ [rowOne, rowTwo, rowThree] at enrolled
    simp only [List.mem_cons, List.not_mem_nil, or_false] at enrolled
    rcases enrolled with rfl | rfl | rfl
    · exact supportedObserved world (safe refLeftTail rfl)
    · exact supportedObserved world (safe refLeftTail rfl)
    · norm_num only [Band.Contains, MetaAnalysisTarget.Row.rawBand, rowThree, studyThree, Rat.cast_zero, Rat.cast_one]
      exact ⟨world.property.1, world.property.2⟩

theorem pooled_original_keeps_signed_rows_fallback_and_one_risk_charge :
    profilePool.band = ⟨1 / 80, 79 / 80⟩ ∧ rowThree.rawBand = studyThree.fallback ∧
    Risk.Bound UniformUnit.law {world | ¬ profilePool.band.Contains (pooledMeaning.target world)} (1 / 20) := by
  have checked := replayed_pooled_risk resultPool rfl pooled pooledMeaning (by decide +kernel)
    rfl (by decide +kernel) (by decide +kernel)
  refine ⟨rfl, rfl, ?_⟩
  have bound := checked.2.2
  norm_num [profilePool] at bound
  exact bound

open GeoLean.Statistics.InferenceTarget (Hypothesis)

private noncomputable def experiment (selected : Request) (profile : Tested) (comparison : Hypothesis)
    (scope : selected.target = .hypothesis refExperimentLaw refExperimentPopulation profile.registration comparison)
    (valid : comparison.Valid) (effect : ℝ) (bandOrdered : profile.band.Ordered) (enclosed : profile.band.Contains effect)
    (zero : profile.risk = 0) : EquivalenceTarget.Experiment Unit selected where
  lawOriginal := refExperimentLaw
  population := refExperimentPopulation
  registration := profile.registration
  coverageWarrant := profile.coverage
  comparison := comparison
  exact_target := scope
  registered := valid
  law := Measure.dirac ()
  probability := inferInstance
  effect := effect
  interval := fun _ => profile.band
  intervals_ordered := fun _ => bandOrdered
  risk := profile.risk
  risk_valid := by simp [zero]
  coverage := by
    refine ⟨?_⟩
    have absent : {world : Unit | ¬ profile.band.Contains effect} = ∅ := by ext world; simp [enclosed]
    rw [absent, measureReal_empty]
    simp [zero]

private noncomputable def nullExperiment : EquivalenceTarget.Experiment Unit selectedNull :=
  experiment _ profileNull (.pointNull 0) rfl (by decide) 0 (by decide +kernel)
    (by norm_num [Band.Contains, profileNull]) rfl

private noncomputable def equivalentExperiment : EquivalenceTarget.Experiment Unit selectedEquivalent :=
  experiment _ profileEquivalent (.equivalence (-1 / 2) (1 / 2)) rfl (by decide +kernel) 0 (by decide +kernel)
    (by norm_num [Band.Contains, profileEquivalent]) rfl

private noncomputable def adverseExperiment : EquivalenceTarget.Experiment Unit selectedAdverse :=
  experiment _ profileAdverse (.equivalence (-1 / 2) (1 / 2)) rfl (by decide +kernel) (3 / 4) (by decide +kernel)
    (by norm_num [Band.Contains, profileAdverse]) rfl

private noncomputable def unresolvedExperiment : EquivalenceTarget.Experiment Unit selectedUnresolved :=
  experiment _ profileUnresolved (.equivalence (-1 / 2) (1 / 2)) rfl (by decide +kernel) 0 (by decide +kernel)
    (by norm_num [Band.Contains, profileUnresolved]) rfl

theorem original_comparisons_keep_four_distinct_outcomes :
    nullExperiment.verdict () = .nullUnresolved ∧ equivalentExperiment.verdict () = .equivalent ∧
    adverseExperiment.verdict () = .outsideEquivalence ∧ unresolvedExperiment.verdict () = .equivalenceUnresolved :=
  ⟨(replayed_hypothesis_assertion resultNull rfl nullExperiment () rfl rfl rfl).2.2.1.symm,
    (replayed_hypothesis_assertion resultEquivalent rfl equivalentExperiment () rfl rfl rfl).2.2.1.symm,
    (replayed_hypothesis_assertion resultAdverse rfl adverseExperiment () rfl rfl rfl).2.2.1.symm,
    (replayed_hypothesis_assertion resultUnresolved rfl unresolvedExperiment () rfl rfl rfl).2.2.1.symm⟩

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

#guard (nativeCheck requestTextPrediction resultTextPrediction (.predicted profilePrediction)).toOption == some ()
#guard refusal (replaySelected requestTextObservation resultTextPrediction) == some .resultRequestMismatch
#guard refusal (replaySelected requestTextObservation (resultTextObservation.replace
  ("\"support\":" ++ pin refObservationSupport) ("\"support\":" ++ pin refHeldOutRow))) == some .resultProfileMismatch
#guard refusal (nativeCheck requestTextPrediction (resultTextPrediction.replace (pin refHeldOutRow) (pin refFittingRow))
  (.predicted profilePrediction)) == some .nativeProfileMismatch
#guard refusal (nativeCheck requestTextPrediction (resultTextPrediction.replace (pin refHeldOutRow) (pin refCalibrationRow))
  (.predicted profilePrediction)) == some .nativeProfileMismatch
#guard refusal (replaySelected requestTextPrediction (resultTextPrediction.replace
  ("\"observed_rows\":[" ++ pin refHeldOutRow ++ "]")
  ("\"observed_rows\":[" ++ pin refHeldOutRow ++ "," ++ pin refHeldOutRow ++ "]"))) == some .resultProfileMismatch
#guard refusal (nativeCheck requestTextPool (resultTextPool.replace (pin refSharedGenealogy) (pin refPoolingAlignment))
  (.pooled profilePool)) == some .nativeProfileMismatch
#guard refusal (nativeCheck requestTextPool (resultTextPool.replace "\"conditional_risk\":\"1/20\""
  "\"conditional_risk\":\"1/10\"") (.pooled profilePool)) == some .nativeProfileMismatch
#guard refusal (replaySelected requestTextPool (resultTextPool.replace ("\"study\":" ++ pin refStudy3)
  ("\"study\":" ++ pin refStudy1))) == some .resultProfileMismatch
#guard refusal (replaySelected requestTextNull (resultTextNull.replace "null_unresolved" "equivalent"))
  == some .resultProfileMismatch
#guard refusal (replaySelected requestTextUnresolved (resultTextUnresolved.replace "equivalence_unresolved" "equivalent"))
  == some .resultProfileMismatch
#guard refusal (replaySelected requestTextAdverse (resultTextAdverse.replace "outside_equivalence" "equivalent"))
  == some .resultProfileMismatch
#guard refusal (replaySelected requestTextEquivalent (resultTextEquivalent.replace "\"risk\":\"0/1\"" "\"risk\":\"2/1\""))
  == some .resultRejected
#guard refusal (replaySelected (requestTextEquivalent.replace "\"lower\":\"-1/2\"" "\"lower\":\"1/2\"")
  resultTextEquivalent) == some .invalidTarget

#print axioms bounded_observation_preserves_its_exact_support
#print axioms original_predictive_score_retains_independent_evaluation_roles
#print axioms pooled_original_keeps_signed_rows_fallback_and_one_risk_charge
#print axioms original_comparisons_keep_four_distinct_outcomes

end GeoLean.InferenceEvidenceSourceFixture
