import GeoLean.Statistics.AdaptiveRiskUseSource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.AdaptiveRiskUseFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open AdaptiveRiskUse AdaptiveRiskUseSource
open GeoLean.Wire MeasureTheory Set
open scoped unitInterval

set_option maxRecDepth 30000
set_option maxHeartbeats 14000000

private def requestText := include_str "../../fixtures/adaptive_risk_use/request.json"
private def issuedText := include_str "../../fixtures/adaptive_risk_use/issued-report.json"
private def declinedText := include_str "../../fixtures/adaptive_risk_use/declined-report.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 8192}

private def lawOriginal : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩
private def procedureOriginal : SourceIndex :=
  ⟨"sha256:0de2e3e88f098ec474d2216ff1812aa2e832b608b95b842116408b8537bb7a2e", 138⟩
private def fixedOriginal : SourceIndex :=
  ⟨"sha256:97c287d734dfa7bd3384f6b6fb72eee5c7683662f420d1145117d29b92fea458", 43⟩
private def trainingOriginal : SourceIndex :=
  ⟨"sha256:d3ce42c5d2cb57aa22423bac0548e4a58a5ff637575e3e59eabd9d2d6ada2299", 80⟩
private def protected1 : SourceIndex :=
  ⟨"sha256:76ca60c370d809309fc123cfa0c535f4766ed14961e0fc7f8dd3f032abeabd90", 55⟩
private def protected2 : SourceIndex :=
  ⟨"sha256:9e0bc77ae80fbf8dcf0ba8390be315d744cc561597ddc5154e1034c9ed5b9e30", 55⟩
private def leftEvent : SourceIndex :=
  ⟨"sha256:c5a56709ea5f78d2f28c6f918a18ae537e06f0ae0b1b425c200556de8621608f", 37⟩
private def rightEvent : SourceIndex :=
  ⟨"sha256:dd5bf19ac6413d994e9683cfe11e4f323439de9cb93c98c113e4ca1816300e7b", 37⟩
private def leftProof : SourceIndex :=
  ⟨"sha256:328379500b82c0d46a0a3225db3566667c1d4a63789c06618c9ee62ba9216566", 67⟩
private def rightProof : SourceIndex :=
  ⟨"sha256:528e313c9a0730c67f23685d3c7297d90bea4dbd32559b8deaef5ed063c8bb7f", 72⟩
private def leftAttempt : SourceIndex :=
  ⟨"sha256:8ff22fa42cd0d831c116006a64cfaad84cad03f82b29589754fe1e0a2b3ae46f", 56⟩
private def rightAttempt : SourceIndex :=
  ⟨"sha256:82a73683cee7f0bd50a9e7a5c486f024787aaa30d93c54d6fbe6863f1a890d7b", 57⟩
private def repeatedAttempt : SourceIndex :=
  ⟨"sha256:f52e08c4358c1d416ec6b76f37becda896449b966d84546094c99751313f03fa", 63⟩
private def completedOriginal : SourceIndex :=
  ⟨"sha256:f3c53e62c20fecf96ac059184339f0aee530723b2083e0d614725a71bd0b17dd", 69⟩
private def failedOriginal : SourceIndex :=
  ⟨"sha256:d394ba1470c2ef786a6feac1627eeedf40474f6e8e5f775c5b9bdc4c2acda840", 66⟩
private def withheldOriginal : SourceIndex :=
  ⟨"sha256:08f3401dff5aa19de02c0bb305c511192cd204a657cb4bff17f353ce0a53753b", 68⟩

private def roles : Partition := ⟨[trainingOriginal], [protected1, protected2]⟩
private def method : Method := .fixed 2 fixedOriginal
private def leftTicket : Ticket := ⟨⟨leftEvent, leftProof, 1 / 20⟩, method⟩
private def rightTicket : Ticket := ⟨⟨rightEvent, rightProof, 1 / 10⟩, method⟩
private def leftUse : Use := ⟨leftAttempt, roles.protectedInputs, leftEvent, leftProof, method⟩
private def rightUse : Use := ⟨rightAttempt, roles.protectedInputs, rightEvent, rightProof, method⟩
private def repeatedUse : Use := ⟨repeatedAttempt, roles.protectedInputs, leftEvent, leftProof, method⟩
private def declared : Declaration :=
  ⟨lawOriginal, procedureOriginal, roles, [leftUse, rightUse, repeatedUse], [leftTicket, rightTicket], 3 / 20⟩

private def receipts : List Receipt :=
  [⟨leftAttempt, completedOriginal, .completed⟩, ⟨rightAttempt, failedOriginal, .failed⟩,
    ⟨repeatedAttempt, withheldOriginal, .withheld⟩]
private def issuedReport : Report := ⟨declared, 3 / 20, receipts, some leftAttempt⟩
private def declinedReport : Report := ⟨declared, 3 / 20, receipts, none⟩

private theorem request_loaded :
    Fields.decodeBytes decodeRequest (raw requestText) limits = some declared := by decide +kernel

private def issuedCertificate : OriginalCertificate (raw requestText) (raw issuedText) limits :=
  ⟨declared, issuedReport, request_loaded, by decide +kernel, rfl, by decide +kernel,
    by decide +kernel, rfl, by decide +kernel⟩

private def declinedCertificate : OriginalCertificate (raw requestText) (raw declinedText) limits :=
  ⟨declared, declinedReport, request_loaded, by decide +kernel, rfl, issuedCertificate.valid,
    issuedCertificate.exact_risk, rfl, trivial⟩

private def accepts (original : String) (expected : Report) : Bool :=
  match replay (raw requestText) (raw original) limits with
  | .ok checked => decide (checked.selected = declared ∧ checked.report = expected)
  | .error _ => false

#guard accepts issuedText issuedReport
#guard accepts declinedText declinedReport

private def leftTail : Set I := {draw | (draw : ℝ) ≤ 1 / 20}
private def rightTail : Set I := {draw | (draw : ℝ) ≤ 9 / 10}ᶜ

private theorem left_measured : MeasurableSet leftTail :=
  measurableSet_le measurable_subtype_coe measurable_const

private theorem right_measured : MeasurableSet rightTail :=
  (measurableSet_le measurable_subtype_coe measurable_const).compl

private theorem left_mass : UniformUnit.law.real leftTail = 1 / 20 :=
  UniformUnit.threshold_mass _ (by norm_num) (by norm_num)

private theorem right_mass : UniformUnit.law.real rightTail = 1 / 10 := by
  let lower : Set I := {draw | (draw : ℝ) ≤ 9 / 10}
  have lower_measured : MeasurableSet lower := measurableSet_le measurable_subtype_coe measurable_const
  have mass : UniformUnit.law.real lower = 9 / 10 := UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  have partition := measureReal_add_measureReal_compl (μ := UniformUnit.law) lower_measured
  rw [measureReal_univ_eq_one, mass] at partition
  change UniformUnit.law.real lowerᶜ = _
  linarith

private def resolve (original : SourceIndex) : Set I :=
  if original = leftEvent then leftTail else if original = rightEvent then rightTail else ∅

private theorem different_events : rightEvent ≠ leftEvent := by decide +kernel

private noncomputable def meaning : DependentRiskSource.Interpretation (Ω := I) declared.riskPlan where
  lawOriginal := lawOriginal
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  event := resolve
  measurable_events := by
    intro original _
    unfold resolve
    split_ifs
    · exact left_measured
    · exact right_measured
    · exact MeasurableSet.empty
  marginals := by
    intro row present
    change row ∈ [leftTicket.marginal, rightTicket.marginal] at present
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl
    · refine ⟨?_⟩
      norm_num [leftTicket, resolve, left_mass]
    · refine ⟨?_⟩
      norm_num [rightTicket, resolve, different_events, right_mass]

private noncomputable def choice (draw : I) : Option Use :=
  if (draw : ℝ) ≤ 1 / 40 then some repeatedUse
  else if (draw : ℝ) ≤ 1 / 20 then some leftUse
  else if 9 / 10 < (draw : ℝ) then some rightUse else none

private noncomputable def selector : Selector I declared where
  choose := choice
  enrolled := by
    intro draw use witness
    unfold choice at witness
    split_ifs at witness <;> cases witness <;> simp [declared]

private theorem actual_failing_events : selector.issuedFailure resolve = leftTail ∪ rightTail := by
  ext draw
  change (∃ use, choice draw = some use ∧ draw ∈ resolve use.event) ↔ draw ∈ leftTail ∪ rightTail
  constructor
  · rintro ⟨use, chosen, failed⟩
    unfold choice at chosen
    split_ifs at chosen <;> cases chosen
    · exact Or.inl (by simpa [repeatedUse, resolve] using failed)
    · exact Or.inl (by simpa [leftUse, resolve] using failed)
    · exact Or.inr (by simpa [rightUse, resolve, different_events] using failed)
  · rintro (left | right)
    · change (draw : ℝ) ≤ 1 / 20 at left
      by_cases first : (draw : ℝ) ≤ 1 / 40
      · exact ⟨repeatedUse, by rw [choice, if_pos first], by simpa [repeatedUse, resolve, leftTail] using left⟩
      · exact ⟨leftUse, by rw [choice, if_neg first, if_pos left], by simpa [leftUse, resolve, leftTail] using left⟩
    · change ¬ ((draw : ℝ) ≤ 9 / 10) at right
      have high := lt_of_not_ge right
      have beyondLeft : ¬ (draw : ℝ) ≤ 1 / 20 := by linarith
      have beyondFirst : ¬ (draw : ℝ) ≤ 1 / 40 := by linarith
      refine ⟨rightUse, by rw [choice, if_neg beyondFirst, if_neg beyondLeft, if_pos high], ?_⟩
      simpa [rightUse, resolve, different_events, rightTail] using right

theorem original_issued_failure_bound : UniformUnit.law.real (selector.issuedFailure resolve) ≤ (3 / 20 : ℝ) := by
  have coverage := (issuedCertificate.conditional_issued_failure selector meaning).bound
  simpa only [meaning, issuedCertificate, issuedReport, Rat.cast_div, Rat.cast_ofNat] using coverage

theorem exact_failure_exceeds_both_fixed_candidate_risks :
    UniformUnit.law.real (selector.issuedFailure resolve) = (3 / 20 : ℝ) ∧
      (1 / 20 : ℝ) < UniformUnit.law.real (selector.issuedFailure resolve) ∧
      (1 / 10 : ℝ) < UniformUnit.law.real (selector.issuedFailure resolve) := by
  have separate : Disjoint leftTail rightTail := by
    rw [Set.disjoint_left]
    intro draw first second
    change (draw : ℝ) ≤ 1 / 20 at first
    change ¬ ((draw : ℝ) ≤ 9 / 10) at second
    exact second (first.trans (by norm_num))
  rw [actual_failing_events, measureReal_union separate right_measured, left_mass, right_mass]
  norm_num

theorem repeated_original_has_one_ticket :
    (declared.riskPlan.total = (3 / 20 : ℚ)) ∧
      DependentRiskSource.eventUnion resolve (repeatedUse.event :: declared.riskPlan.uses) =
        DependentRiskSource.eventUnion resolve declared.riskPlan.uses := by
  refine ⟨by decide +kernel, declared.repeat_original_keeps_union resolve ?_⟩
  simp [declared]

theorem declined_retains_every_attempt :
    declinedCertificate.report.receipts.map Receipt.status = [.completed, .failed, .withheld] ∧
      declinedCertificate.report.issued = none := ⟨rfl, rfl⟩

private def refusal (request report : String) : Option Failure :=
  match replay (raw request) (raw report) limits with
  | .ok _ => none
  | .error error => some error

private def changeBoth (original replacement : String) : Option Failure :=
  refusal (requestText.replace original replacement) (issuedText.replace original replacement)

private def originalJson (source : SourceIndex) : String :=
  "{\"bytes\":" ++ toString source.bytes ++ ",\"sha256\":\"" ++ source.digest ++ "\"}"

private def fixedJson : String :=
  r#"{"count":2,"kind":"fixed","protocol":"# ++ originalJson fixedOriginal ++ "}"

private def useJson (attempt event warrant : SourceIndex) (authority : String) : String :=
  r#"{"attempt":"# ++ originalJson attempt ++ r#","event":"# ++ originalJson event ++
  r#","inputs":["# ++ originalJson protected1 ++ "," ++ originalJson protected2 ++
  r#"],"method":"# ++ authority ++ r#","warrant":"# ++ originalJson warrant ++ "}"

private def ticketJson (event warrant : SourceIndex) (risk : String) : String :=
  r#"{"event":"# ++ originalJson event ++ r#","method":"# ++ fixedJson ++
  r#","risk":""# ++ risk ++ r#"","warrant":"# ++ originalJson warrant ++ "}"

private def receiptJson (attempt outcome : SourceIndex) (status : String) : String :=
  r#"{"attempt":"# ++ originalJson attempt ++ r#","outcome_original":"# ++ originalJson outcome ++
  r#","status":""# ++ status ++ r#""}"#

private def stoppedJson (rule : SourceIndex) : String :=
  r#"{"kind":"registered_stop","filtration":"# ++ originalJson trainingOriginal ++
  r#","stop_rule":"# ++ originalJson rule ++ "}"

private def importanceJson (support : SourceIndex) : String :=
  r#"{"kind":"importance","count":2,"target_law":"# ++ originalJson lawOriginal ++
  r#","proposal_law":"# ++ originalJson procedureOriginal ++ r#","target_event":"# ++ originalJson leftEvent ++
  r#","density_support":"# ++ originalJson support ++ r#","second_moment":"# ++ originalJson rightProof ++
  r#","enclosure":"# ++ originalJson fixedOriginal ++ "}"

private def leftReceipt := receiptJson leftAttempt completedOriginal "completed"
private def rightReceipt := receiptJson rightAttempt failedOriginal "failed"
private def repeatedReceipt := receiptJson repeatedAttempt withheldOriginal "withheld"
private def leftUseJson := useJson leftAttempt leftEvent leftProof fixedJson
private def leftTicketJson := ticketJson leftEvent leftProof "1/20"
private def rightTicketJson := ticketJson rightEvent rightProof "1/10"
private def issuedOriginal := r#""issued":"# ++ originalJson leftAttempt

#guard changeBoth (r#""inputs":["# ++ originalJson protected1) (r#""inputs":["# ++ originalJson trainingOriginal) ==
  some .invalidPlan
#guard changeBoth (r#""inputs":["# ++ originalJson protected1 ++ "," ++ originalJson protected2)
  (r#""inputs":["# ++ originalJson protected1 ++ "," ++ originalJson protected1) == some .invalidPlan
#guard changeBoth r#""count":2"# r#""count":1"# == some .invalidPlan
#guard changeBoth (originalJson repeatedAttempt) (originalJson rightAttempt) == some .invalidPlan
#guard changeBoth rightTicketJson (ticketJson leftEvent rightProof "1/10") == some .invalidPlan
#guard changeBoth ("," ++ rightTicketJson) "" == some .invalidPlan
#guard changeBoth leftUseJson (useJson leftAttempt leftEvent rightProof fixedJson) == some .invalidPlan
#guard changeBoth leftUseJson (useJson leftAttempt leftEvent leftProof (stoppedJson fixedOriginal)) == some .invalidPlan
#guard changeBoth leftUseJson (useJson leftAttempt leftEvent leftProof (importanceJson leftProof)) == some .invalidPlan
#guard changeBoth r#""maximum_risk":"3/20""# r#""maximum_risk":"1/10""# == some .invalidPlan
#guard changeBoth leftTicketJson (ticketJson leftEvent leftProof "-1/20") == some .invalidPlan
#guard refusal requestText (issuedText.replace (originalJson lawOriginal) (originalJson procedureOriginal)) ==
  some .scopeMismatch
#guard refusal requestText (issuedText.replace r#""failure_upper":"3/20""# r#""failure_upper":"1/5""#) ==
  some .riskMismatch
#guard refusal requestText (issuedText.replace (leftReceipt ++ "," ++ rightReceipt) (rightReceipt ++ "," ++ leftReceipt)) ==
  some .attemptsMismatch
#guard refusal requestText (issuedText.replace ("," ++ repeatedReceipt) "") == some .attemptsMismatch
#guard refusal requestText (issuedText.replace ("," ++ rightReceipt) "") == some .attemptsMismatch
#guard refusal requestText (issuedText.replace issuedOriginal (r#""issued":"# ++ originalJson rightAttempt)) ==
  some .issuanceMismatch
#guard refusal requestText (issuedText.replace issuedOriginal (r#""issued":"# ++ originalJson repeatedAttempt)) ==
  some .issuanceMismatch
#guard refusal requestText (issuedText.replace r#""status":"failed""# r#""status":"ignored""#) ==
  some .reportRejected
#guard refusal requestText (issuedText.replace r#""outcome_original":"# r#""opaque_output":"#) ==
  some .reportRejected
#guard refusal requestText (issuedText.replace r#""failure_upper":"# r#""actual_sampling_proven":true,"failure_upper":"#) ==
  some .reportRejected
#guard refusal issuedText issuedText == some .requestRejected

private def importancePlanRequest := requestText.replace fixedJson (importanceJson leftProof)
private def importancePlanReport := issuedText.replace fixedJson (importanceJson leftProof)
private def importanceLeftUse := useJson leftAttempt leftEvent leftProof (importanceJson leftProof)

#guard (refusal importancePlanRequest importancePlanReport).isNone
#guard refusal (importancePlanRequest.replace importanceLeftUse
    (useJson leftAttempt leftEvent leftProof (importanceJson rightProof)))
  (importancePlanReport.replace importanceLeftUse
    (useJson leftAttempt leftEvent leftProof (importanceJson rightProof))) == some .invalidPlan

private def stoppedPlanRequest := requestText.replace fixedJson (stoppedJson fixedOriginal)
private def stoppedPlanReport := issuedText.replace fixedJson (stoppedJson fixedOriginal)
private def stoppedLeftUse := useJson leftAttempt leftEvent leftProof (stoppedJson fixedOriginal)

#guard (refusal stoppedPlanRequest stoppedPlanReport).isNone
#guard refusal (stoppedPlanRequest.replace stoppedLeftUse
    (useJson leftAttempt leftEvent leftProof (stoppedJson procedureOriginal)))
  (stoppedPlanReport.replace stoppedLeftUse
    (useJson leftAttempt leftEvent leftProof (stoppedJson procedureOriginal))) == some .invalidPlan

#print axioms original_issued_failure_bound
#print axioms exact_failure_exceeds_both_fixed_candidate_risks
#print axioms repeated_original_has_one_ticket
#print axioms declined_retains_every_attempt

end GeoLean.AdaptiveRiskUseFixture
