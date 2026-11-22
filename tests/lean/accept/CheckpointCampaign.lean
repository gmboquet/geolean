import GeoLean.Statistics.CheckpointCampaignSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.CheckpointCampaignFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open CheckpointCampaign CheckpointCampaignSource
open GeoLean.Wire MeasureTheory Set
open scoped unitInterval MeasureTheory

set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def requestText := include_str "../../fixtures/checkpoint_campaign/request.json"
private def issuedText := include_str "../../fixtures/checkpoint_campaign/issued-report.json"
private def declinedText := include_str "../../fixtures/checkpoint_campaign/declined-report.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 16384}

private def familyOriginal : SourceIndex :=
  ⟨"sha256:39edad3cdab3a8315ab30b1a7e9d67fc8f47f7a24e23b98ae8d7237b38f89797", 165⟩

private def lawOriginal : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩

private def selectorOriginal : SourceIndex :=
  ⟨"sha256:ab0206b846c8b26b4216ecf78cfa9e8af5672a38d97ae1404a5f79e6f8ba3b9a", 105⟩

private def rosterOriginal : SourceIndex :=
  ⟨"sha256:44bd02b1767cbfa3b60fc8a58e5e9c30487f6afd35477a611582e162ef6053be", 1916⟩

private def developmentOriginal : SourceIndex :=
  ⟨"sha256:f8622d76e58e819ce28d0faddb11f2e8f1481ebb3c1079407d8dc54c2042fe2d", 83⟩

private def block1Original : SourceIndex :=
  ⟨"sha256:4aabaa33013f2f45e740f02fd98301793c79f7ba3d27e2498aee553758405955", 797⟩

private def block1Dependence : SourceIndex :=
  ⟨"sha256:a83ffd7ec5f53d01aefbefd55f416542fdb5f052de9fae033db21bb80eff8f5f", 56⟩

private def block1Footprint : SourceIndex :=
  ⟨"sha256:fdc548cf3d5680732a893522604ff9d26a88be6dee6629eec8ef2e2c1e18f26e", 47⟩

private def block1Window : SourceIndex :=
  ⟨"sha256:99f7664292422bce6cf43a43dc3e2a92fddf47bac313221ce2c364dbaf5c8834", 56⟩

private def block1Event : SourceIndex :=
  ⟨"sha256:47176a708949bd214ee5680ebc885bf8ae7cea5d3913449a82ba4cadb2eccd34", 48⟩

private def block1Instrument : SourceIndex :=
  ⟨"sha256:cca39b84156da69add44df844f61115dddbc8fe76b17d4a93923f8a3115a6abf", 49⟩

private def block1Observation1 : SourceIndex :=
  ⟨"sha256:7aa2bfd02e7526d251bc05a9463cb59880e41014a747ce9376c86c3e1932aef5", 73⟩

private def block1Observation2 : SourceIndex :=
  ⟨"sha256:fc4562cc74cdf5773a9328a3007f2248801679d467f146bb45eae7878556066a", 73⟩

private def block1 : Block :=
  ⟨block1Original, block1Dependence, ⟨block1Footprint, block1Window, block1Event, block1Instrument⟩, [block1Observation1, block1Observation2]⟩

private def block2Original : SourceIndex :=
  ⟨"sha256:38b14d042c5a70e22b0b0cd6382d84f64f03dfe111a74449a6962520320bb686", 797⟩

private def block2Dependence : SourceIndex :=
  ⟨"sha256:ff991e67df061c06212725d985c4358de56b127b015e9a916376377f01c0bfac", 56⟩

private def block2Footprint : SourceIndex :=
  ⟨"sha256:9b34b742da62dbbd3cc7e1ce0c21b45dc90f6bc6402b2603dc437067f83fd244", 47⟩

private def block2Window : SourceIndex :=
  ⟨"sha256:b94941977c0f6e11c98bd42dd5ab8008e3526bc1909523a8f58e322c0c7f449a", 56⟩

private def block2Event : SourceIndex :=
  ⟨"sha256:cc9815058536db3c9d335249301cca135645e6a3c28958aa9a26c3843257364c", 48⟩

private def block2Instrument : SourceIndex :=
  ⟨"sha256:ce5a32c2adc700b17b17b39a928f35cf45619f3606abcbffcdcec31b3d46c478", 49⟩

private def block2Observation1 : SourceIndex :=
  ⟨"sha256:f7cde89a865a5523b6cfa012220de0dbf9c38abc22af0631d9e3cf24cd96edd0", 73⟩

private def block2Observation2 : SourceIndex :=
  ⟨"sha256:163626afc9c234bffd263e1f275bc42be273eb0deda69bd11237417fe93d3f17", 73⟩

private def block2 : Block :=
  ⟨block2Original, block2Dependence, ⟨block2Footprint, block2Window, block2Event, block2Instrument⟩, [block2Observation1, block2Observation2]⟩

private def protectedRoster : Roster :=
  ⟨rosterOriginal, [developmentOriginal], [block1, block2]⟩

private def boundPrompt : SourceIndex :=
  ⟨"sha256:532017b3639710355edf035bc8861b8bdf38438f738a91cbfe307a66566135f3", 64⟩

private def boundBaseline : SourceIndex :=
  ⟨"sha256:ae58f642935c0e21f9c9d40e11f0b5699dc6270700161ac3dda126ff9f9bfa53", 77⟩

private def boundTaskFamily : SourceIndex :=
  ⟨"sha256:fbc1c7b3ef2cd918883d26fa70bfd3ba6933bdfbbf817346db1c0196feb7801c", 69⟩

private def boundSourceFamily : SourceIndex :=
  ⟨"sha256:b966e8c779696598417bc138547b9cacf308ba4662d68880d06ed6901dbd28aa", 71⟩

private def boundEvaluation : SourceIndex :=
  ⟨"sha256:2e16ac492e537b72c126a147202561b92b8ef06827143316ab7ec25c5b01cef2", 73⟩

private def aCampaignOriginal : SourceIndex :=
  ⟨"sha256:b2c4f6b3bf972333650086ab14b7d5159b2a9d9e574b6892b4c619515961e02c", 159⟩

private def aProtocol : SourceIndex :=
  ⟨"sha256:a92d9c1920e1b13193f001fa200b5fc279f73a767b1c8b9e9b72f258eb4e182a", 74⟩

private def a0ComparisonOriginal : SourceIndex :=
  ⟨"sha256:898eccae6e87d5cff0d46e0afd3fe96bb4be8e8a75762c1b361d2b4f4bc26105", 948⟩

private def a0Candidate : SourceIndex :=
  ⟨"sha256:876891e3db0fdfecce3ff6982bfeea5213f99b463a95d8c85c2fce6e22396d2a", 50⟩

private def a0Generation : SourceIndex :=
  ⟨"sha256:cc703a08ff92f9ca4314f2d8da310d991940f8f1cc32cb25edbb9ccd36e3e00b", 51⟩

private def a0Prior : SourceIndex :=
  ⟨"sha256:19ce09e977ed7b0faf33cafd94e064520ff1758b74f35d8d026b0b2eb64a6a6a", 107⟩

private def a0Comparison : Comparison :=
  ⟨a0ComparisonOriginal, boundPrompt, boundBaseline, a0Candidate, boundTaskFamily, boundSourceFamily, a0Generation, boundEvaluation, a0Prior⟩

private def a0ReservationOriginal : SourceIndex :=
  ⟨"sha256:2570c3460ccb8bbcd93e91c24cd105e7387f9e7e9149e76ea88c394c213a2a65", 305⟩

private def a0Reservation : Reservation :=
  ⟨a0ReservationOriginal, a0Comparison, 0, [block1Original, block2Original], 1, 2, some 10, .failed, 1/40⟩

private def a1ComparisonOriginal : SourceIndex :=
  ⟨"sha256:5cc63f6ea8825f8e97e152cbab6bc2e1ac373e0e5a274ef59ff60e0d758087e4", 948⟩

private def a1Candidate : SourceIndex :=
  ⟨"sha256:4a96101d6578de027ea7056480dec858d187d79d6d02117f586d716d3f373f3d", 50⟩

private def a1Generation : SourceIndex :=
  ⟨"sha256:0483b74862e035d956073b97314b523e3b73ad119ec206afdc88fcee65381d8f", 51⟩

private def a1Prior : SourceIndex :=
  ⟨"sha256:c638ccee406eb739bf71e1d496483e34a7aef5744ec76cc810c98a685fbbaa05", 111⟩

private def a1Comparison : Comparison :=
  ⟨a1ComparisonOriginal, boundPrompt, boundBaseline, a1Candidate, boundTaskFamily, boundSourceFamily, a1Generation, boundEvaluation, a1Prior⟩

private def a1ReservationOriginal : SourceIndex :=
  ⟨"sha256:b18471482c22ded47f2693d7dd45fc32fb15c42d15075551d55b5b73ba5283bb", 306⟩

private def a1Reservation : Reservation :=
  ⟨a1ReservationOriginal, a1Comparison, 1, [block1Original, block2Original], 2, 4, some 11, .completed, 1/120⟩

private def aCampaign : Campaign :=
  ⟨aCampaignOriginal, aProtocol, 1/2, [a0Reservation, a1Reservation]⟩

private def bCampaignOriginal : SourceIndex :=
  ⟨"sha256:f2da2fffbb8a0e1180521c2da810398a1c5f8dbb00c2332688b05a0fc4cc2aa6", 159⟩

private def bProtocol : SourceIndex :=
  ⟨"sha256:e1d07b62d56edb40a4db00c5cce8544a26d9bcebc006baadf2edc0a43d982627", 74⟩

private def b0ComparisonOriginal : SourceIndex :=
  ⟨"sha256:5eb7dc5e73193ed997bf3b0c730c68af38d19a34da3500aac5d345fc7e9f689f", 948⟩

private def b0Candidate : SourceIndex :=
  ⟨"sha256:677e7ad94f101f7e562471bf63480171edc95f04bf152e5791658fc76d2bf615", 50⟩

private def b0Generation : SourceIndex :=
  ⟨"sha256:37fd02ce65da684b9d23be952fb13dd651cfc13e5f7d2c74a52c1d5a367eaada", 51⟩

private def b0Prior : SourceIndex :=
  ⟨"sha256:19ce09e977ed7b0faf33cafd94e064520ff1758b74f35d8d026b0b2eb64a6a6a", 107⟩

private def b0Comparison : Comparison :=
  ⟨b0ComparisonOriginal, boundPrompt, boundBaseline, b0Candidate, boundTaskFamily, boundSourceFamily, b0Generation, boundEvaluation, b0Prior⟩

private def b0ReservationOriginal : SourceIndex :=
  ⟨"sha256:c163bee9e9bc44c137a7c5b6c793b8c8a6b0b034e76593cecb90ef8ac6e25aa9", 305⟩

private def b0Reservation : Reservation :=
  ⟨b0ReservationOriginal, b0Comparison, 0, [block1Original, block2Original], 1, 3, none, .withheld, 1/40⟩

private def b1ComparisonOriginal : SourceIndex :=
  ⟨"sha256:1aeb85e32a1ba4f035700c42a6f8bccf4d2bde75181827455ffd2ff20a3bf7e8", 948⟩

private def b1Candidate : SourceIndex :=
  ⟨"sha256:787cf8332128221fc8cb60e61d4ec3078e0526e61a7f7dfcddf310a4b7a94007", 50⟩

private def b1Generation : SourceIndex :=
  ⟨"sha256:8897eb812cfaea33a150958b3023149f35386b06094155dddcb74919cd0b2fdf", 51⟩

private def b1Prior : SourceIndex :=
  ⟨"sha256:559a7f89af8e8a9dcf2e9c139a657c1800c1a27150b2b1de16c96dfbcac6b311", 112⟩

private def b1Comparison : Comparison :=
  ⟨b1ComparisonOriginal, boundPrompt, boundBaseline, b1Candidate, boundTaskFamily, boundSourceFamily, b1Generation, boundEvaluation, b1Prior⟩

private def b1ReservationOriginal : SourceIndex :=
  ⟨"sha256:1d7e0af613edff0c67a034304c8690b8b4d2dd1a65a0f702c8903495885d7f5d", 306⟩

private def b1Reservation : Reservation :=
  ⟨b1ReservationOriginal, b1Comparison, 1, [block1Original, block2Original], 4, 5, some 12, .completed, 1/120⟩

private def bCampaign : Campaign :=
  ⟨bCampaignOriginal, bProtocol, 1/2, [b0Reservation, b1Reservation]⟩

private def a0Outcome : SourceIndex :=
  ⟨"sha256:67c73d82496e828e82193802ea915099210fa7c27bb894fde504b492bd3be455", 191⟩

private def a1Outcome : SourceIndex :=
  ⟨"sha256:78bf9c02752a8b080c39dcf6dc8f794ca4bde01fefd8407bd75dcadc69d224e8", 194⟩

private def b0Outcome : SourceIndex :=
  ⟨"sha256:9143eaa26cc7f920c8007c26df59bdcf17d59c2b3529b59ee01aa0220f72ed6a", 195⟩

private def b1Outcome : SourceIndex :=
  ⟨"sha256:87de2b19a9f23b2b3ca9fa885eae6d0cf86cb1bc965a2b7aaeb494243127d09d", 194⟩

private def selected : Declaration :=
  ⟨familyOriginal, lawOriginal, selectorOriginal, protectedRoster, 1 / 10, [aCampaign, bCampaign]⟩

private def receipts : List Receipt :=
  [⟨a0ReservationOriginal, .failed, a0Outcome⟩, ⟨a1ReservationOriginal, .completed, a1Outcome⟩, ⟨b0ReservationOriginal, .withheld, b0Outcome⟩, ⟨b1ReservationOriginal, .completed, b1Outcome⟩]

private def issuedReport : Report := ⟨selected, receipts, 1 / 15, 1 / 10, some b1ReservationOriginal⟩
private def declinedReport : Report := ⟨selected, receipts, 1 / 15, 1 / 10, none⟩

private theorem request_loaded : Fields.decodeBytes decodeRequest (raw requestText) limits = some selected := by
  decide +kernel

private def issuedCertificate : OriginalCertificate (raw requestText) (raw issuedText) limits :=
  ⟨selected, issuedReport, request_loaded, by decide +kernel, rfl, by decide +kernel, rfl,
    by decide +kernel, rfl, by decide +kernel⟩

private def declinedCertificate : OriginalCertificate (raw requestText) (raw declinedText) limits :=
  ⟨selected, declinedReport, request_loaded, by decide +kernel, rfl, issuedCertificate.valid, rfl,
    issuedCertificate.exact_charge, rfl, trivial⟩

private def accepts (packet : String) (expected : Report) : Bool :=
  match replay (raw requestText) (raw packet) limits with
  | .ok checked => decide (checked.selected = selected ∧ checked.report = expected)
  | .error _ => false

#guard accepts issuedText issuedReport
#guard accepts declinedText declinedReport

private def referenceSpace : MeasurableSpace I := inferInstance

private def referenceHistory : Filtration ℕ referenceSpace where
  seq := fun position => if position < 10 then ⊥ else referenceSpace
  mono' := by
    intro first later ordered
    by_cases early : first < 10
    · simp only [if_pos early]
      exact bot_le
    · have noLonger : ¬ later < 10 := by omega
      change (if first < 10 then ⊥ else referenceSpace) ≤ (if later < 10 then ⊥ else referenceSpace)
      rw [if_neg early, if_neg noLonger]
  le' := by intro n; split_ifs <;> first | exact bot_le | exact le_rfl

private def leftTail : Set I := {draw | (draw : ℝ) ≤ 1 / 120}
private def rightTail : Set I := {draw | (draw : ℝ) ≤ 119 / 120}ᶜ

private theorem left_measurable : MeasurableSet leftTail :=
  measurableSet_le measurable_subtype_coe measurable_const

private theorem right_measurable : MeasurableSet rightTail :=
  (measurableSet_le measurable_subtype_coe measurable_const).compl

private theorem left_mass : UniformUnit.law.real leftTail = 1 / 120 :=
  UniformUnit.threshold_mass _ (by norm_num) (by norm_num)

private theorem right_mass : UniformUnit.law.real rightTail = 1 / 120 := by
  let lower : Set I := {draw | (draw : ℝ) ≤ 119 / 120}
  have measurable : MeasurableSet lower := measurableSet_le measurable_subtype_coe measurable_const
  have mass : UniformUnit.law.real lower = 119 / 120 := UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  have partition := measureReal_add_measureReal_compl (μ := UniformUnit.law) measurable
  rw [measureReal_univ_eq_one, mass] at partition
  change UniformUnit.law.real lowerᶜ = _
  linarith

private def bad (campaign ordinal : ℕ) : Set I :=
  if ordinal = 0 then ∅ else if campaign = 0 then leftTail else rightTail

private theorem bad_measurable (campaign ordinal : ℕ) : MeasurableSet (bad campaign ordinal) := by
  unfold bad
  split_ifs
  · exact MeasurableSet.empty
  · exact left_measurable
  · exact right_measurable

private theorem bad_mass (campaign : CampaignIndex selected) (index : OrdinalIndex (selected.campaignAt campaign)) :
    UniformUnit.law.real (bad campaign.val index.val) ≤
      (((selected.campaignAt campaign).atOrdinal index).reservedRisk : ℝ) := by
  change Fin 2 at campaign
  fin_cases campaign <;> change Fin 2 at index <;> fin_cases index
  · change UniformUnit.law.real ∅ ≤ ((1 / 40 : ℚ) : ℝ)
    norm_num
  · change UniformUnit.law.real leftTail ≤ ((1 / 120 : ℚ) : ℝ)
    rw [left_mass]
    norm_num
  · change UniformUnit.law.real ∅ ≤ ((1 / 40 : ℚ) : ℝ)
    norm_num
  · change UniformUnit.law.real rightTail ≤ ((1 / 120 : ℚ) : ℝ)
    rw [right_mass]
    norm_num

private noncomputable def meaning : Interpretation I selected where
  originalLaw := lawOriginal
  exact_law := rfl
  law := ⟨UniformUnit.law, inferInstance⟩
  history := referenceHistory
  attempt := fun campaign index =>
    let row := (selected.campaignAt campaign).atOrdinal index
    { exactWarrant := row.comparison.priorHistoryValidity
      same_warrant := rfl
      prior := ⊥
      prior_le := bot_le
      falsePromotion := bad campaign.val index.val
      measured := bad_measurable _ _
      conditional := by
        rw [condExp_bot, integral_indicator_one (bad_measurable campaign.val index.val)]
        exact Filter.Eventually.of_forall fun _ => bad_mass campaign index }
  exact_prior := by
    intro campaign index
    change Fin 2 at campaign
    fin_cases campaign <;> change Fin 2 at index <;> fin_cases index <;> rfl

private def aSecond : IssuedComparison selected := ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩
private def bSecond : IssuedComparison selected := ⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩

private noncomputable def choose (draw : I) : Option (IssuedComparison selected) :=
  if (draw : ℝ) ≤ 1 / 120 then some aSecond
  else if 119 / 120 < (draw : ℝ) then some bSecond else none

private def chosenFailure : Set I :=
  {draw | ∃ chosen, choose draw = some chosen ∧
    draw ∈ meaning.ordinalFailure chosen.1 chosen.2.val}

private theorem left_event_exact : meaning.ordinalFailure aSecond.1 aSecond.2.val = leftTail := rfl
private theorem right_event_exact : meaning.ordinalFailure bSecond.1 bSecond.2.val = rightTail := rfl

private theorem chosen_events : chosenFailure = leftTail ∪ rightTail := by
  ext draw
  constructor
  · rintro ⟨chosen, issued, failed⟩
    unfold choose at issued
    split_ifs at issued <;> cases issued
    · exact Or.inl (left_event_exact ▸ failed)
    · exact Or.inr (right_event_exact ▸ failed)
  · rintro (left | right)
    · have early : (draw : ℝ) ≤ 1 / 120 := left
      exact ⟨aSecond, by rw [choose, if_pos early], left_event_exact.symm ▸ left⟩
    · have later : 119 / 120 < (draw : ℝ) := lt_of_not_ge right
      have notEarly : ¬ (draw : ℝ) ≤ 1 / 120 := by linarith
      exact ⟨bSecond, by rw [choose, if_neg notEarly, if_pos later], right_event_exact.symm ▸ right⟩

theorem original_familywise_bound :
    UniformUnit.law.real chosenFailure ≤ (1 / 10 : ℝ) := by
  have bound := issuedCertificate.conditional_issued_bound meaning choose
  simpa only [issuedCertificate, issuedReport, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using bound

theorem checkpoint_selection_exceeds_one_completed_charge :
    UniformUnit.law.real chosenFailure = (1 / 60 : ℝ) ∧
      (1 / 120 : ℝ) < UniformUnit.law.real chosenFailure := by
  have separate : Disjoint leftTail rightTail := by
    refine Set.disjoint_left.mpr ?_
    intro draw left right
    change (draw : ℝ) ≤ 1 / 120 at left
    change ¬ ((draw : ℝ) ≤ 119 / 120) at right
    exact right (left.trans (by norm_num))
  rw [chosen_events, measureReal_union separate right_measurable, left_mass, right_mass]
  norm_num

theorem declined_still_charges_failed_and_withheld :
    declinedCertificate.report.chargedRisk = (1 / 15 : ℚ) ∧
      declinedCertificate.report.receipts.map Receipt.disposition =
        [.failed, .completed, .withheld, .completed] ∧ declinedCertificate.report.issued = none :=
  ⟨rfl, rfl, rfl⟩

private def refusal (request packet : String) : Option Failure :=
  match replay (raw request) (raw packet) limits with
  | .ok _ => none
  | .error error => some error

private def changeBoth (original replacement : String) : Option Failure :=
  refusal (requestText.replace original replacement) (issuedText.replace original replacement)

private def originalJson (source : SourceIndex) : String :=
  "{\"bytes\":" ++ toString source.bytes ++ ",\"sha256\":\"" ++ source.digest ++ "\"}"

private def supportJson (footprint window event instrument : SourceIndex) : String :=
  r#"{"event":"# ++ originalJson event ++ r#","footprint":"# ++ originalJson footprint ++
  r#","instrument":"# ++ originalJson instrument ++ r#","time_window":"# ++ originalJson window ++ "}"

private def receiptJson (reservation outcome : SourceIndex) (status : String) : String :=
  r#"{"disposition":""# ++ status ++ r#"","outcome_original":"# ++ originalJson outcome ++
  r#","reservation":"# ++ originalJson reservation ++ "}"

private def a0Receipt := receiptJson a0ReservationOriginal a0Outcome "failed"
private def a1Receipt := receiptJson a1ReservationOriginal a1Outcome "completed"
private def b0Receipt := receiptJson b0ReservationOriginal b0Outcome "withheld"
private def b1Receipt := receiptJson b1ReservationOriginal b1Outcome "completed"
private def expectedIssue := r#""issued":"# ++ originalJson b1ReservationOriginal

#guard changeBoth (originalJson block2Dependence) (originalJson block1Dependence) == some .invalidJournal
#guard changeBoth (supportJson block2Footprint block2Window block2Event block2Instrument)
  (supportJson block1Footprint block1Window block1Event block1Instrument) == some .invalidJournal
#guard changeBoth (originalJson block2Observation1) (originalJson block1Observation1) == some .invalidJournal
#guard changeBoth (originalJson developmentOriginal) (originalJson block1Observation1) == some .invalidJournal
#guard changeBoth (originalJson block2Original) (originalJson block1Original) == some .invalidJournal
#guard changeBoth (r#""observations":["# ++ originalJson block2Observation1 ++ "," ++ originalJson block2Observation2 ++ "]")
  r#""observations":[]"# == some .invalidJournal
#guard changeBoth (r#""blocks":["# ++ originalJson block1Original ++ "," ++ originalJson block2Original ++ "]")
  (r#""blocks":["# ++ originalJson block1Original ++ "," ++ originalJson block1Observation1 ++ "]") == some .invalidJournal
#guard changeBoth r#""first_exposure":11"# r#""first_exposure":3"# == some .invalidJournal
#guard changeBoth r#""frozen_at":4"# r#""frozen_at":5"# == some .invalidJournal
#guard changeBoth r#""ordinal":1"# r#""ordinal":0"# == some .invalidJournal
#guard changeBoth (originalJson b0ReservationOriginal) (originalJson a0ReservationOriginal) == some .invalidJournal
#guard changeBoth (originalJson bCampaignOriginal) (originalJson aCampaignOriginal) == some .invalidJournal
#guard changeBoth r#""reserved_risk":"1/40""# r#""reserved_risk":"0/1""# == some .invalidJournal
#guard changeBoth r#""weight":"1/2""# r#""weight":"3/4""# == some .invalidJournal
#guard changeBoth r#""disposition":"withheld""# r#""disposition":"completed""# == some .invalidJournal

#guard refusal requestText (issuedText.replace (originalJson boundPrompt) (originalJson boundTaskFamily)) ==
  some .journalMismatch
#guard refusal requestText (issuedText.replace (originalJson a1Candidate) (originalJson a0Candidate)) ==
  some .journalMismatch
#guard refusal requestText (issuedText.replace (originalJson b1Generation) (originalJson b0Generation)) ==
  some .journalMismatch
#guard refusal requestText (issuedText.replace (originalJson boundSourceFamily) (originalJson boundTaskFamily)) ==
  some .journalMismatch
#guard refusal requestText (issuedText.replace (originalJson b1Prior) (originalJson a1Prior)) ==
  some .journalMismatch
#guard refusal requestText (issuedText.replace (a0Receipt ++ "," ++ a1Receipt) (a1Receipt ++ "," ++ a0Receipt)) ==
  some .receiptsMismatch
#guard refusal requestText (issuedText.replace ("," ++ b0Receipt) "") == some .receiptsMismatch
#guard refusal requestText (issuedText.replace b1Receipt (receiptJson b1ReservationOriginal b1Outcome "rolled_back")) ==
  some .receiptsMismatch
#guard refusal requestText (issuedText.replace r#""charged_risk":"1/15""# r#""charged_risk":"1/40""#) ==
  some .chargeMismatch
#guard refusal requestText (issuedText.replace r#""conditional_family_limit":"1/10""# r#""conditional_family_limit":"1/20""#) ==
  some .familyLimitMismatch
#guard refusal requestText (issuedText.replace expectedIssue (r#""issued":"# ++ originalJson a0ReservationOriginal)) ==
  some .issuanceMismatch
#guard refusal requestText (issuedText.replace expectedIssue (r#""issued":"# ++ originalJson b0ReservationOriginal)) ==
  some .issuanceMismatch
#guard changeBoth r#""disposition":"completed""# r#""disposition":"rolled_back""# == some .issuanceMismatch
#guard refusal requestText (issuedText.replace r#""charged_risk":"# r#""study_sampling_proved":true,"charged_risk":"#) ==
  some .reportRejected
#guard refusal issuedText issuedText == some .requestRejected

#print axioms original_familywise_bound
#print axioms checkpoint_selection_exceeds_one_completed_charge
#print axioms declined_still_charges_failed_and_withheld

end GeoLean.CheckpointCampaignFixture
