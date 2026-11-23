import GeoLean.Statistics.InferenceConditionedSource

namespace GeoLean.InferenceConditionedSourceFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.InferenceTarget (Request)
open GeoLean.Statistics.InferenceTargetSource
open GeoLean.Statistics.InferenceConditionedSource
open GeoLean.Statistics.FiniteConditioning
open GeoLean.Statistics.IdentifiedSetTarget
open GeoLean.Wire
open Set
open scoped BigOperators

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
  ⟨"sha256:71df1fc2f4911f81509843417bfae1efb8508b43869b1b7f9fda1f5edf06d7a9", 99⟩
private def refCausalClosedClass : SourceIndex :=
  ⟨"sha256:6ddd8e95775346bb1f3801987b438df449bca2dc15de191b7465f5305a7cbc97", 204⟩
private def refCausalClosedRegistration : SourceIndex :=
  ⟨"sha256:52d73df14b414276e908401295f64e3c2a33f12eebc0814d911476900f219fd8", 785⟩
private def refCausalEstimand : SourceIndex :=
  ⟨"sha256:14a94ae67a76c72570e08f557da3a41faaaabf39174f3eb8bf5854ccf2f1e146", 188⟩
private def refCausalMethod : SourceIndex :=
  ⟨"sha256:90b1d1316d6b299cbd4c444bc7e7945d6b87b1f2b5e597cb193fdec7ffb694c0", 107⟩
private def refCausalOpenClass : SourceIndex :=
  ⟨"sha256:d760fd6fe10552de39ab574c23349af994d6a321b25cf19c2cadf6c1c84eed91", 210⟩
private def refCausalOpenRegistration : SourceIndex :=
  ⟨"sha256:fa61e3dc6825d004b1c35969946622ee93805b00b57c6abb38753c708c97d505", 777⟩
private def refDiscrepancy : SourceIndex :=
  ⟨"sha256:6aa6c4ac4a17266d20c0f44d4bee73dc832565a289b1a4909cf71e65775d1cf8", 64⟩
private def refExactMethod : SourceIndex :=
  ⟨"sha256:6ec949706aa05a1b2fccabb478f2472fe0abeb62ad9680f098f6bdbfb305bc1d", 84⟩
private def refFiniteError : SourceIndex :=
  ⟨"sha256:889ef15fdc57923972a05cdcda462a6f608165a7f56435167e29045fd756d6c4", 184⟩
private def refForward : SourceIndex :=
  ⟨"sha256:dccfa451b5244b7da5f7ce202321007fe01660ce7ee2bace57f9942c6d9552de", 50⟩
private def refFullRegistration : SourceIndex :=
  ⟨"sha256:7441e28f601dfd15c606b00d9b67bb4c80672724c5d13a73e70e384c207b985e", 845⟩
private def refIdentityMap : SourceIndex :=
  ⟨"sha256:04bba3b83a1aa163499e99bd1df2de70417b186a6fa0a5c67b6e4ae85f264a7b", 54⟩
private def refInformativeSummary : SourceIndex :=
  ⟨"sha256:698877e0454b6800e061fa487d145699df31f8d0eecacaf993bea1ba0f008373", 266⟩
private def refIntervention : SourceIndex :=
  ⟨"sha256:d4c619b2ac57d3db30de80f306ce342610769d8ef07be929c7d40c1b2f8c7fe2", 110⟩
private def refInverseClass : SourceIndex :=
  ⟨"sha256:509455e4c3042944e4ed1a0eb3433cab08ab9973aacce141e1f8e43408974a2a", 65⟩
private def refInverseEmptyMeasurement : SourceIndex :=
  ⟨"sha256:ab14de5de373cd357c53fcfea2ed0babded3829394800c28e15d3f7dd6d61d7d", 66⟩
private def refInverseEmptyRegistration : SourceIndex :=
  ⟨"sha256:5f71e7335fe9e0d49d8dcbc44e24b76cfccce424ae75f36cb8405045a78a074d", 741⟩
private def refInverseEmptySolutions : SourceIndex :=
  ⟨"sha256:7be75b270751ec174a8530f9df91796ebc7a6ac3485c3a2225aa1b3f5cd6cffc", 385⟩
private def refInverseEstimand : SourceIndex :=
  ⟨"sha256:5e4ae4c7529632a460a9052214cd55f57ccc51adf4cffbab3a9c49a500137404", 88⟩
private def refInverseMethod : SourceIndex :=
  ⟨"sha256:be5c0fd57042236430ffa5ea631438c1b6ba0b33df893bc922ad0b505d34c901", 84⟩
private def refInversePositiveMeasurement : SourceIndex :=
  ⟨"sha256:a5f5cd39fa64684411e06a62218b8fb39ac57ab672dfb7aed384e5e0c601fd00", 68⟩
private def refInversePositiveRegistration : SourceIndex :=
  ⟨"sha256:a72fc8e58338d1de2d6aff34e84bb0d285e2336c0a8994207fa7c1b91e4a681c", 744⟩
private def refInversePositiveSolutions : SourceIndex :=
  ⟨"sha256:fbe1aaa13f1759d00b73b3fe3f743c88dc85b109671c9e5307562fa19d31ab4a", 393⟩
private def refLaw : SourceIndex :=
  ⟨"sha256:02ffa7029c235852dadfa1138ec64d2e44f86460f0324dae3910b0dd8bafce71", 331⟩
private def refNumericError : SourceIndex :=
  ⟨"sha256:c6573a8137528f3149730242e74840fd3e7ae769a3113010e4f65ec35bd10f64", 153⟩
private def refObservation : SourceIndex :=
  ⟨"sha256:60c837e7bc71712b5aa97019ba8d627535c522fc73ab150f383a02ac6f7ce17c", 150⟩
private def refObservedLaw : SourceIndex :=
  ⟨"sha256:45842e834de0a011af8f5ef2d7a89d0ea847ca737b314f3ed5683355f4b18bb1", 74⟩
private def refPrior : SourceIndex :=
  ⟨"sha256:bb83ceab93b73fe47e78c4d2f14d9a2e7089fa1ea06be6ba7a0d316161632d4f", 71⟩
private def refProposalMethod : SourceIndex :=
  ⟨"sha256:0d1bffe7333c0ab41fc51e6da32ba990a40828fe339f365e796a6b6a74d4a694", 104⟩
private def refProposalRegistration : SourceIndex :=
  ⟨"sha256:65e95e5f173cd998633259e05097e4cbf07a99076460cb020b4e013df3ae4298", 850⟩
private def refProposalRun : SourceIndex :=
  ⟨"sha256:f007fbed577872ec0bfb3a101d8d148ecbd0cb8d62acfe8a9a38a4c669687c1c", 213⟩
private def refProposalWeights : SourceIndex :=
  ⟨"sha256:5508ea3b0bbf59d2af55c856530d0b8cfa9f959f65bd6a8ade0ae1fb2b0e7805", 289⟩
private def refQuery : SourceIndex :=
  ⟨"sha256:2cc7ea60d0887fca8af2fc44d706045013c40143db38c901de857e377875bb74", 80⟩
private def refRankOutcome : SourceIndex :=
  ⟨"sha256:28c0b986bfccf803b4bfe8db284d4cea79c0732616cac87e3c28b500ffcdcefe", 191⟩
private def refRankScope : SourceIndex :=
  ⟨"sha256:ec348b8d61d3faff7fe3ec1fe339d262da16acb7553fc7db51b5eaa6c243a4bb", 202⟩
private def refSimulator : SourceIndex :=
  ⟨"sha256:5933bb2748e57efc387e7d76b45f347bdf1c8964a40da07b47328a734e60815f", 86⟩
private def refSummaryMap : SourceIndex :=
  ⟨"sha256:3ee3d0a0883353a79f8c057e2f9dc847397bad686d6c08bfc76ea8ee9a8f0cd3", 52⟩
private def refSummaryObserved : SourceIndex :=
  ⟨"sha256:25eb3ecfff385561c6c46554af080d05e3c26f5a84246d0b85a391cddf3b1bec", 263⟩
private def refSummaryRegistration : SourceIndex :=
  ⟨"sha256:26148fa67215c383125010b12f0d54eb9846a71a38e14dc93dc8d61ede5cb4be", 966⟩
private def refTightRegistration : SourceIndex :=
  ⟨"sha256:9b05fc961e4e0eb9d431e997b26d9913f08939050aec439c75edb813783d5015", 1096⟩
private def refWideRegistration : SourceIndex :=
  ⟨"sha256:6180b5af5c73595b216ff7477691faae38495609d0dac283d064a74c33579acd", 1095⟩

private def requestTextFull := include_str "../../fixtures/inference_conditioned/full-request.json"
private def resultTextFull := include_str "../../fixtures/inference_conditioned/full-result.json"
private def selectedFull : Request :=
  ⟨refFullRegistration, refCandidate, refQuery,
    refExactMethod, outputType,
    .posterior refLaw refSimulator refPrior (.full refObservation)⟩
private def profileFull : Bayesian :=
  ⟨refQuery, (3 / 4), (0), .exact⟩
private def requestFull := checkedRequest requestTextFull selectedFull (by decide +kernel) (by decide +kernel)
private def resultFull := checkedResult requestFull resultTextFull (.bayesian profileFull)
  (by decide +kernel) (by decide +kernel)

private def requestTextSummary := include_str "../../fixtures/inference_conditioned/summary-request.json"
private def resultTextSummary := include_str "../../fixtures/inference_conditioned/summary-result.json"
private def selectedSummary : Request :=
  ⟨refSummaryRegistration, refCandidate, refQuery,
    refExactMethod, outputType,
    .posterior refLaw refSimulator refPrior (.summary refSummaryMap refSummaryObserved)⟩
private def profileSummary : Bayesian :=
  ⟨refQuery, (1 / 2), (0), .exact⟩
private def requestSummary := checkedRequest requestTextSummary selectedSummary (by decide +kernel) (by decide +kernel)
private def resultSummary := checkedResult requestSummary resultTextSummary (.bayesian profileSummary)
  (by decide +kernel) (by decide +kernel)

private def requestTextTight := include_str "../../fixtures/inference_conditioned/tight-request.json"
private def resultTextTight := include_str "../../fixtures/inference_conditioned/tight-result.json"
private def selectedTight : Request :=
  ⟨refTightRegistration, refCandidate, refQuery,
    refExactMethod, outputType,
    .posterior refLaw refSimulator refPrior (.approximate refIdentityMap refInformativeSummary refDiscrepancy (0))⟩
private def profileTight : Bayesian :=
  ⟨refQuery, (3 / 4), (0), .exact⟩
private def requestTight := checkedRequest requestTextTight selectedTight (by decide +kernel) (by decide +kernel)
private def resultTight := checkedResult requestTight resultTextTight (.bayesian profileTight)
  (by decide +kernel) (by decide +kernel)

private def requestTextWide := include_str "../../fixtures/inference_conditioned/wide-request.json"
private def resultTextWide := include_str "../../fixtures/inference_conditioned/wide-result.json"
private def selectedWide : Request :=
  ⟨refWideRegistration, refCandidate, refQuery,
    refExactMethod, outputType,
    .posterior refLaw refSimulator refPrior (.approximate refIdentityMap refInformativeSummary refDiscrepancy (1))⟩
private def profileWide : Bayesian :=
  ⟨refQuery, (1 / 2), (0), .exact⟩
private def requestWide := checkedRequest requestTextWide selectedWide (by decide +kernel) (by decide +kernel)
private def resultWide := checkedResult requestWide resultTextWide (.bayesian profileWide)
  (by decide +kernel) (by decide +kernel)

private def requestTextProposal := include_str "../../fixtures/inference_conditioned/proposal-request.json"
private def resultTextProposal := include_str "../../fixtures/inference_conditioned/proposal-result.json"
private def selectedProposal : Request :=
  ⟨refProposalRegistration, refCandidate, refQuery,
    refProposalMethod, outputType,
    .posterior refLaw refSimulator refPrior (.full refObservation)⟩
private def profileProposal : Bayesian :=
  ⟨refQuery, (79 / 100), (31 / 100), .proposal refProposalWeights refProposalRun refFiniteError refNumericError⟩
private def requestProposal := checkedRequest requestTextProposal selectedProposal (by decide +kernel) (by decide +kernel)
private def resultProposal := checkedResult requestProposal resultTextProposal (.bayesian profileProposal)
  (by decide +kernel) (by decide +kernel)

private def requestTextInversePositive := include_str "../../fixtures/inference_conditioned/inverse-positive-request.json"
private def resultTextInversePositive := include_str "../../fixtures/inference_conditioned/inverse-positive-result.json"
private def selectedInversePositive : Request :=
  ⟨refInversePositiveRegistration, refCandidate, refInverseEstimand,
    refInverseMethod, outputType,
    .deterministicInverse refForward refInverseClass refInversePositiveMeasurement⟩
private def profileInversePositive : Inversion :=
  ⟨refInversePositiveSolutions, .feasible⟩
private def requestInversePositive := checkedRequest requestTextInversePositive selectedInversePositive (by decide +kernel) (by decide +kernel)
private def resultInversePositive := checkedResult requestInversePositive resultTextInversePositive (.inverse profileInversePositive)
  (by decide +kernel) (by decide +kernel)

private def requestTextInverseEmpty := include_str "../../fixtures/inference_conditioned/inverse-empty-request.json"
private def resultTextInverseEmpty := include_str "../../fixtures/inference_conditioned/inverse-empty-result.json"
private def selectedInverseEmpty : Request :=
  ⟨refInverseEmptyRegistration, refCandidate, refInverseEstimand,
    refInverseMethod, outputType,
    .deterministicInverse refForward refInverseClass refInverseEmptyMeasurement⟩
private def profileInverseEmpty : Inversion :=
  ⟨refInverseEmptySolutions, .infeasible⟩
private def requestInverseEmpty := checkedRequest requestTextInverseEmpty selectedInverseEmpty (by decide +kernel) (by decide +kernel)
private def resultInverseEmpty := checkedResult requestInverseEmpty resultTextInverseEmpty (.inverse profileInverseEmpty)
  (by decide +kernel) (by decide +kernel)

private def requestTextCausalOpen := include_str "../../fixtures/inference_conditioned/causal-open-request.json"
private def resultTextCausalOpen := include_str "../../fixtures/inference_conditioned/causal-open-result.json"
private def selectedCausalOpen : Request :=
  ⟨refCausalOpenRegistration, refCandidate, refCausalEstimand,
    refCausalMethod, outputType,
    .causal refCausalOpenClass refObservedLaw refIntervention .sharp .sharp⟩
private def profileCausalOpen : Identified :=
  ⟨(0), (1), .sharp, .sharp⟩
private def requestCausalOpen := checkedRequest requestTextCausalOpen selectedCausalOpen (by decide +kernel) (by decide +kernel)
private def resultCausalOpen := checkedResult requestCausalOpen resultTextCausalOpen (.identified profileCausalOpen)
  (by decide +kernel) (by decide +kernel)

private def requestTextCausalClosed := include_str "../../fixtures/inference_conditioned/causal-closed-request.json"
private def resultTextCausalClosed := include_str "../../fixtures/inference_conditioned/causal-closed-result.json"
private def selectedCausalClosed : Request :=
  ⟨refCausalClosedRegistration, refCandidate, refCausalEstimand,
    refCausalMethod, outputType,
    .causal refCausalClosedClass refObservedLaw refIntervention .attained .attained⟩
private def profileCausalClosed : Identified :=
  ⟨(0), (1), .attained, .attained⟩
private def requestCausalClosed := checkedRequest requestTextCausalClosed selectedCausalClosed (by decide +kernel) (by decide +kernel)
private def resultCausalClosed := checkedResult requestCausalClosed resultTextCausalClosed (.identified profileCausalClosed)
  (by decide +kernel) (by decide +kernel)

private def replaySelected (request result : String) : Except Failure Profile := do
  let selected ← replayRequest (raw request) limits
  let checked ← replay selected (raw result)
  return checked.packet.profile
#guard (replaySelected requestTextFull resultTextFull).toOption == some (.bayesian profileFull)
#guard (replaySelected requestTextSummary resultTextSummary).toOption == some (.bayesian profileSummary)
#guard (replaySelected requestTextTight resultTextTight).toOption == some (.bayesian profileTight)
#guard (replaySelected requestTextWide resultTextWide).toOption == some (.bayesian profileWide)
#guard (replaySelected requestTextProposal resultTextProposal).toOption == some (.bayesian profileProposal)
#guard (replaySelected requestTextInversePositive resultTextInversePositive).toOption == some (.inverse profileInversePositive)
#guard (replaySelected requestTextInverseEmpty resultTextInverseEmpty).toOption == some (.inverse profileInverseEmpty)
#guard (replaySelected requestTextCausalOpen resultTextCausalOpen).toOption == some (.identified profileCausalOpen)
#guard (replaySelected requestTextCausalClosed resultTextCausalClosed).toOption == some (.identified profileCausalClosed)

private def joint : Joint Bool Bool where
  mass parameter observed := if parameter = observed then 3 / 8 else 1 / 8
  nonnegative := by
    intro parameter observed
    cases parameter <;> cases observed <;> norm_num
  normalized := by norm_num [Fintype.sum_bool]

private def fullRule : Selection Bool Bool := .full true
private def summaryRule : Selection Bool Unit := .summary (fun _ => ()) ()
private def distance (left right : Bool) : ℚ := if left = right then 0 else 1
private def neighborhood (tolerance : ℚ) : Selection Bool Bool := .approximate id true distance tolerance

private def fullPosterior : Posterior joint fullRule := ⟨by decide +kernel⟩
private def summaryPosterior : Posterior joint summaryRule := ⟨by decide +kernel⟩
private def tightPosterior : Posterior joint (neighborhood 0) := ⟨by decide +kernel⟩
private def widePosterior : Posterior joint (neighborhood 1) := ⟨by decide +kernel⟩
private def query : Finset Bool := {true}

private def bayesian {Summary : Type*} [DecidableEq Summary] {rule : Selection Bool Summary}
    (request : Request) (profile : Bayesian) (condition : GeoLean.Statistics.InferenceTarget.Conditioning)
    (target : request.target = .posterior refLaw refSimulator refPrior condition)
    (binding : RuleMeaning condition rule) (exactQuery : profile.query = request.estimand)
    (posterior : Posterior joint rule) (calculation : Calculation profile posterior query) :
    BayesianMeaning request profile joint rule :=
  ⟨refLaw, refSimulator, refPrior, condition, target, binding, exactQuery, query, posterior, calculation⟩

private def fullMeaning : BayesianMeaning selectedFull profileFull joint fullRule :=
  bayesian _ _ _ rfl (.full refObservation true) rfl fullPosterior (.exact rfl (by decide +kernel) rfl)

private def summaryMeaning : BayesianMeaning selectedSummary profileSummary joint summaryRule :=
  bayesian _ _ _ rfl (.summary refSummaryMap refSummaryObserved (fun _ => ()) ()) rfl summaryPosterior
    (.exact rfl (by decide +kernel) rfl)

private def tightMeaning : BayesianMeaning selectedTight profileTight joint (neighborhood 0) :=
  bayesian _ _ _ rfl (.approximate refIdentityMap refInformativeSummary refDiscrepancy id true distance 0)
    rfl tightPosterior (.exact rfl (by decide +kernel) rfl)

private def wideMeaning : BayesianMeaning selectedWide profileWide joint (neighborhood 1) :=
  bayesian _ _ _ rfl (.approximate refIdentityMap refInformativeSummary refDiscrepancy id true distance 1)
    rfl widePosterior (.exact rfl (by decide +kernel) rfl)

theorem originals_select_different_conditioned_queries :
    |fullPosterior.query query - 3 / 4| ≤ 0 ∧ |summaryPosterior.query query - 1 / 2| ≤ 0 ∧
    |tightPosterior.query query - 3 / 4| ≤ 0 ∧ |widePosterior.query query - 1 / 2| ≤ 0 :=
  ⟨(replayed_bayesian_encloses resultFull rfl fullMeaning).2,
    (replayed_bayesian_encloses resultSummary rfl summaryMeaning).2,
    (replayed_bayesian_encloses resultTight rfl tightMeaning).2,
    (replayed_bayesian_encloses resultWide rfl wideMeaning).2⟩

private def positiveProposal : Proposal joint fullRule.event where
  mass parameter := if parameter then 1 / 4 else 3 / 4
  nonnegative := by intro parameter; cases parameter <;> norm_num
  normalized := by norm_num [Fintype.sum_bool]
  supports := by intro parameter _; cases parameter <;> norm_num

private def run : RunEstimate fullPosterior query where
  proposal := positiveProposal
  proposalOriginal := refProposalWeights
  runOriginal := refProposalRun
  finiteErrorWarrant := refFiniteError
  numericalWarrant := refNumericError
  momentEstimate := 1 / 3
  normalizerEstimate := 5 / 12
  minimumNormalizer := 5 / 12
  momentError := 1 / 24
  normalizerError := 1 / 12
  numericalError := 1 / 100
  reported := 79 / 100
  minimum_positive := by decide +kernel
  minimum_le_estimate := by decide +kernel
  exact_moment_error := by decide +kernel
  exact_normalizer_error := by decide +kernel
  exact_numerical_error := by decide +kernel

private def proposalMeaning : BayesianMeaning selectedProposal profileProposal joint fullRule :=
  bayesian _ _ _ rfl (.full refObservation true) rfl fullPosterior (.proposal run rfl rfl (by decide +kernel))

theorem proposal_original_binds_the_finite_error :
    |fullPosterior.query query - 79 / 100| ≤ 31 / 100 :=
  (replayed_bayesian_encloses resultProposal rfl proposalMeaning).2

theorem positive_original_mode_cannot_be_removed :
    ¬ ∃ proposal : Proposal joint fullRule.event, proposal.mass true = 0 := by
  rintro ⟨model, dropped⟩
  have positive := model.supports true (by decide +kernel)
  rw [dropped] at positive
  exact (lt_irrefl 0) positive

private def inverse (measured : ℝ) : Inverse ℝ ℝ :=
  ⟨Set.Ici 0, fun x => x ^ 2, {measured}⟩

private theorem solutionOfFour : ({2} : Set ℝ) = (inverse 4).solutions := by
  ext model
  rw [(inverse 4).solution_iff model]
  change model ∈ ({2} : Set ℝ) ↔ 0 ≤ model ∧ model ^ 2 ∈ ({4} : Set ℝ)
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro rfl
    norm_num
  · rintro ⟨nonnegative, measured⟩
    have factored : (model - 2) * (model + 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp factored <;> linarith

private theorem noNegativeSolution : (∅ : Set ℝ) = (inverse (-1)).solutions := by
  ext model
  rw [(inverse (-1)).solution_iff model]
  change model ∈ (∅ : Set ℝ) ↔ 0 ≤ model ∧ model ^ 2 ∈ ({-1} : Set ℝ)
  simp only [Set.mem_singleton_iff, Set.mem_empty_iff_false, false_iff]
  rintro ⟨_, measured⟩
  nlinarith [sq_nonneg model]

private def inversePositiveMeaning : InverseMeaning selectedInversePositive profileInversePositive (inverse 4) :=
  ⟨refForward, refInverseClass, refInversePositiveMeasurement, rfl, refInversePositiveSolutions, rfl, {2},
    solutionOfFour, ⟨2, by simp⟩⟩

private def inverseEmptyMeaning : InverseMeaning selectedInverseEmpty profileInverseEmpty (inverse (-1)) :=
  ⟨refForward, refInverseClass, refInverseEmptyMeasurement, rfl, refInverseEmptySolutions, rfl, ∅,
    noNegativeSolution, rfl⟩

theorem inverse_originals_preserve_feasible_and_infeasible_status :
    (inverse 4).solutions.Nonempty ∧ (inverse (-1)).solutions = ∅ :=
  ⟨(replayed_deterministic_inverse resultInversePositive rfl inversePositiveMeaning).2.2,
    (replayed_deterministic_inverse resultInverseEmpty rfl inverseEmptyMeaning).2.2⟩

private def causal (supported : Set ℝ) : Causal ℝ Unit :=
  ⟨supported, fun _ => (), (), id⟩

private theorem identifiedSupport (supported : Set ℝ) : (causal supported).identified = supported := by
  ext effect
  simp [causal, Causal.identified, Causal.compatible]

private def openMeaning : IdentifiedMeaning selectedCausalOpen profileCausalOpen (causal (Set.Ioo 0 1)) where
  compatibleClass := refCausalOpenClass
  observedLaw := refObservedLaw
  intervention := refIntervention
  exact_target := rfl
  nonempty := ⟨1 / 2, by change ((1 / 2 : ℝ) ∈ Set.Ioo 0 1) ∧ () = (); norm_num⟩
  lower := by
    change IsGLB (causal (Set.Ioo 0 1)).identified ((0 : ℚ) : ℝ)
    rw [identifiedSupport, Rat.cast_zero]
    exact isGLB_Ioo (by norm_num)
  upper := by
    change IsLUB (causal (Set.Ioo 0 1)).identified ((1 : ℚ) : ℝ)
    rw [identifiedSupport, Rat.cast_one]
    exact isLUB_Ioo (by norm_num)

private def closedMeaning : IdentifiedMeaning selectedCausalClosed profileCausalClosed (causal {0, 1}) where
  compatibleClass := refCausalClosedClass
  observedLaw := refObservedLaw
  intervention := refIntervention
  exact_target := rfl
  nonempty := ⟨0, by change ((0 : ℝ) ∈ ({0, 1} : Set ℝ)) ∧ () = (); simp⟩
  lower := by
    change IsLeast (causal {0, 1}).identified ((0 : ℚ) : ℝ)
    rw [identifiedSupport, Rat.cast_zero]
    norm_num [IsLeast, lowerBounds]
  upper := by
    change IsGreatest (causal {0, 1}).identified ((1 : ℚ) : ℝ)
    rw [identifiedSupport, Rat.cast_one]
    norm_num [IsGreatest, upperBounds]

theorem originals_separate_sharp_limits_and_feasible_endpoints :
    LowerConclusion (causal (Set.Ioo 0 1)).identified ((0 : ℚ) : ℝ) .sharp ∧
    UpperConclusion (causal (Set.Ioo 0 1)).identified ((1 : ℚ) : ℝ) .sharp ∧
    ((0 : ℝ) ∉ (causal (Set.Ioo 0 1)).identified ∧ (1 : ℝ) ∉ (causal (Set.Ioo 0 1)).identified) ∧
    LowerConclusion (causal {0, 1}).identified ((0 : ℚ) : ℝ) .attained ∧
    UpperConclusion (causal {0, 1}).identified ((1 : ℚ) : ℝ) .attained := by
  have checkedOpen := (replayed_identified_scope resultCausalOpen rfl openMeaning).2
  have checkedClosed := (replayed_identified_scope resultCausalClosed rfl closedMeaning).2
  exact ⟨checkedOpen.1, checkedOpen.2.1, by simp [identifiedSupport], checkedClosed.1, checkedClosed.2.1⟩

private def diagnosticText := include_str "../../fixtures/inference_conditioned/full-diagnostic.json"
private def rankDiagnostic : GeoLean.Statistics.InferenceTarget.Diagnostic :=
  ⟨selectedFull, .simulationRank, refRankScope, refRankOutcome⟩

private def originalDiagnostic : DiagnosticCertificate requestFull (raw diagnosticText) :=
  ⟨rankDiagnostic, by decide +kernel, rfl⟩

theorem accepted_rank_diagnostic_has_descriptive_authority :
    (originalDiagnostic.describe (fun _ => False)).authority = .descriptive :=
  originalDiagnostic.descriptive_authority _

#guard ((replayDiagnostic requestFull (raw diagnosticText)).toOption.map
  (fun evidence => (evidence.describe (fun _ => False)).authority)) == some .descriptive

private def refusal (tested : Except Failure α) : Option Failure :=
  match tested with
  | .ok _ => none
  | .error reason => some reason

private def pin (source : SourceIndex) : String :=
  r#"{"bytes":"# ++ toString source.bytes ++ r#","sha256":""# ++ source.digest ++ "\"}"

#guard refusal (replaySelected requestTextFull resultTextSummary) == some .resultRequestMismatch
#guard refusal (replaySelected requestTextTight resultTextFull) == some .resultRequestMismatch
#guard refusal (replaySelected requestTextFull (resultTextFull.replace (pin refObservation) (pin refIdentityMap)))
  == some .resultRequestMismatch
#guard refusal (replaySelected requestTextFull (resultTextFull.replace
  ("\"query\":" ++ pin refQuery) ("\"query\":" ++ pin refForward))) == some .resultProfileMismatch
#guard refusal (replaySelected requestTextFull (resultTextFull.replace "\"numeric_radius\":\"0/1\"" "\"numeric_radius\":\"1/2\""))
  == some .resultProfileMismatch
#guard refusal (replaySelected requestTextFull (resultTextFull.replace "\"estimate\":\"3/4\"" "\"estimate\":\"5/4\""))
  == some .resultProfileMismatch
#guard refusal (replaySelected requestTextWide (resultTextWide.replace "\"tolerance\":\"1/1\"" "\"tolerance\":\"0/1\""))
  == some .resultRequestMismatch
#guard refusal (replaySelected (requestTextWide.replace "\"tolerance\":\"1/1\"" "\"tolerance\":\"-1/1\"")
  resultTextWide) == some .invalidTarget
#guard refusal (replaySelected requestTextProposal (resultTextProposal.replace "\"proposal\":{" "\"truncated_proposal\":{"))
  == some .resultRejected
#guard refusal (replaySelected requestTextInversePositive resultTextInverseEmpty) == some .resultRequestMismatch
#guard refusal (replaySelected requestTextInversePositive (resultTextInversePositive.replace
  "\"status\":\"feasible\"" "\"status\":\"posterior\"")) == some .resultRejected
#guard refusal (replaySelected requestTextCausalOpen (resultTextCausalOpen.replace
  "\"lower_kind\":\"sharp\"" "\"lower_kind\":\"attained\"")) == some .resultProfileMismatch
#guard refusal (replaySelected requestTextCausalClosed (resultTextCausalClosed.replace
  "\"upper_kind\":\"attained\"" "\"upper_kind\":\"outer\"")) == some .resultProfileMismatch
#guard refusal (replaySelected requestTextCausalOpen (resultTextCausalOpen.replace
  "\"lower\":\"0/1\"" "\"lower\":\"2/1\"")) == some .resultRejected
#guard refusal (replayDiagnostic requestSummary (raw diagnosticText)) == some .diagnosticRequestMismatch
#guard refusal (replayDiagnostic requestFull (raw (diagnosticText.replace "\"purpose\":"
  "\"authority\":\"posterior\",\"purpose\":"))) == some .diagnosticRejected

#print axioms originals_select_different_conditioned_queries
#print axioms proposal_original_binds_the_finite_error
#print axioms positive_original_mode_cannot_be_removed
#print axioms inverse_originals_preserve_feasible_and_infeasible_status
#print axioms originals_separate_sharp_limits_and_feasible_endpoints
#print axioms accepted_rank_diagnostic_has_descriptive_authority

end GeoLean.InferenceConditionedSourceFixture
