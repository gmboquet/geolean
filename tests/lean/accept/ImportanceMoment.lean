import GeoLean.Statistics.ImportanceMomentSource
import GeoLean.Statistics.PowerLawRareEvent
import GeoLean.Statistics.AdaptiveRiskWarrants

namespace GeoLean.ImportanceMomentFixture

open GeoLean.Statistics
open ImportanceMomentSource PowerLawRareEvent
open GeoLean.Wire
open MeasureTheory Set

set_option maxRecDepth 20000
set_option maxHeartbeats 9000000

private def requestText := include_str "../../fixtures/importance_moment/conditional-request.json"
private def riskText := include_str "../../fixtures/importance_moment/conditional-risk.json"
private def observedRequest := include_str "../../fixtures/importance_moment/observed-request.json"
private def closedText := include_str "../../fixtures/importance_moment/observed-closed.json"
private def emptyText := include_str "../../fixtures/importance_moment/observed-empty.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 4096}

deriving instance DecidableEq for RiskReport

private def exactScope : Scope :=
  ⟨⟨"sha256:f8ab2f222630a241fad58850dd7012ce72c793ca909812c64b8c89cb7f198828", 78⟩,
   ⟨"sha256:f13888d612fc68e4b11894293715bdce48c449ebf62967e80d16cd2b294ffc7c", 76⟩,
   ⟨"sha256:7ca09b8e447f5021bb1a888544feb29c036c3f8f72effe70defd4f1ce7c04d1f", 60⟩,
   ⟨"sha256:f25bc8ccf14c59db6e6f84afa3f387c44698d56bb16f04f60be4063eb369d480", 103⟩,
   ⟨"sha256:5d9f1c492cdf45a9abf5c511a8bdf8876da3c140c8693af1ffd47181d7559b1d", 58⟩,
   ⟨"sha256:86749b68fbc44bc8cc06f5059f3977c67279c098c82c622c3681f7bc6dee3044", 91⟩⟩
private def selected : Declaration := ⟨exactScope, 512, 9 / 32, 1 / 8, 1 / 20⟩
private def riskReport : RiskReport := ⟨selected, 9 / 256⟩

private theorem request_loaded :
    Fields.decodeBytes decodeRequest (raw requestText) limits = some selected := by decide +kernel

private theorem risk_loaded :
    Fields.decodeBytes decodeRiskReport (raw riskText) limits = some riskReport := by decide +kernel

private def checked : OriginalCertificate (raw requestText) (raw riskText) limits :=
  ⟨selected, riskReport, request_loaded, risk_loaded, ⟨rfl, by decide +kernel, by decide +kernel⟩⟩

private def riskMatches : Bool :=
  match replay (raw requestText) (raw riskText) limits with
  | .ok checked =>
    decide (checked.selected.count = 512 ∧ checked.reported.failureUpper = 9 / 256 ∧
      checked.selected.maximumRisk = 1 / 20)
  | .error _ => false

private def observedMatches (submitted : String) (result : Interval) : Bool :=
  match replayObserved (raw observedRequest) (raw submitted) limits with
  | .ok checked => decide (checked.report.draws.length = 2 ∧ checked.report.interval = result)
  | .error _ => false

#guard riskMatches
#guard observedMatches closedText (.closed (1 / 4) 1)
#guard observedMatches emptyText .empty

private noncomputable def interpreted : Interpretation (Ω := ℝ) selected where
  originals := exactScope
  exact_scope := rfl
  target := target
  target_probability := inferInstance
  proposal := proposal
  proposal_probability := inferInstance
  event := Ioc 0 (1 / 16)
  density := eventDensity (1 / 16)
  square_integrable := event_square_integrable (by norm_num)
  second_moment := by
    rw [rare_event_second_moment]
    norm_num [selected]
  lower := (eventDensity (1 / 16)).draw
  upper := (eventDensity (1 / 16)).draw
  enclosure := fun _ _ => ⟨le_rfl, le_rfl⟩

theorem continuous_original_risk :
    (Importance.samples proposal 512).real interpreted.failure ≤ (9 / 256 : ℝ) := by
  have coverage := checked.conditional_coverage interpreted
  simpa only [checked, riskReport, Rat.cast_div, Rat.cast_ofNat] using coverage

theorem realized_closed_report_excludes_the_true_target :
    ¬ ((1 / 4 : ℝ) ≤ target.real (Ioc (0 : ℝ) (1 / 16)) ∧
      target.real (Ioc (0 : ℝ) (1 / 16)) ≤ 1) := by
  norm_num [rare_event_probability]

private theorem inverse_fourth_power {base : ℝ} (positive : 0 < base) :
    ((base⁻¹) ^ (4 : ℕ)) ^ (-1 / 4 : ℝ) = base := by
  rw [← Real.rpow_natCast_mul (inv_nonneg.mpr positive.le) 4,
    show (↑(4 : ℕ) : ℝ) * (-1 / 4 : ℝ) = -1 by norm_num, Real.rpow_neg_one, inv_inv]

theorem independent_observed_weights :
    (eventDensity (1 / 16)).weight (1 / 16) = (3 / 2 : ℝ) ∧
      (eventDensity (1 / 16)).weight (1 / 2) = 0 ∧
      (eventDensity (1 / 16)).weight (1 / 256) = 3 := by
  have first := inverse_fourth_power (base := (2 : ℝ)) (by norm_num)
  have smallest := inverse_fourth_power (base := (4 : ℝ)) (by norm_num)
  rw [show ((2 : ℝ)⁻¹) ^ (4 : ℕ) = 1 / 16 by norm_num] at first
  rw [show ((4 : ℝ)⁻¹) ^ (4 : ℕ) = 1 / 256 by norm_num] at smallest
  constructor
  · have within : (1 / 16 : ℝ) ∈ Ioc (0 : ℝ) (1 / 16) := by norm_num [mem_Ioc]
    rw [event_weight, indicator_of_mem within, powerDensity, first]
    norm_num
  constructor
  · have outside : (1 / 2 : ℝ) ∉ Ioc (0 : ℝ) (1 / 16) := by norm_num [mem_Ioc]
    rw [event_weight, indicator_of_notMem outside]
  · have within : (1 / 256 : ℝ) ∈ Ioc (0 : ℝ) (1 / 16) := by norm_num [mem_Ioc]
    rw [event_weight, indicator_of_mem within, powerDensity, smallest]
    norm_num

private def riskRefusal (selectedOriginal reportOriginal : String) : Option Failure :=
  match replay (raw selectedOriginal) (raw reportOriginal) limits with
  | .error failure => some failure
  | .ok _ => none

private def changedPolicy (before after : String) : Option Failure :=
  riskRefusal (requestText.replace before after) (riskText.replace before after)

private def observedRefusal (selectedOriginal reportOriginal : String) : Option ObservedFailure :=
  match replayObserved (raw selectedOriginal) (raw reportOriginal) limits with
  | .error failure => some failure
  | .ok _ => none

#guard riskRefusal requestText (riskText.replace
    "f8ab2f222630a241fad58850dd7012ce72c793ca909812c64b8c89cb7f198828"
    "08ab2f222630a241fad58850dd7012ce72c793ca909812c64b8c89cb7f198828") == some .scopeMismatch
#guard riskRefusal requestText (riskText.replace
    "f13888d612fc68e4b11894293715bdce48c449ebf62967e80d16cd2b294ffc7c"
    "013888d612fc68e4b11894293715bdce48c449ebf62967e80d16cd2b294ffc7c") == some .scopeMismatch
#guard riskRefusal requestText (riskText.replace r#""density":"# r#""support_unverified":"#) ==
  some .reportRejected
#guard riskRefusal (requestText.replace r#""moment":"# r#""moment_unverified":"#) riskText ==
  some .requestRejected
#guard changedPolicy r#""maximum_risk":"1/20""# r#""maximum_risk":"1/32""# == some .invalidPolicy
#guard changedPolicy r#""count":512"# r#""count":0"# == some .invalidPolicy
#guard changedPolicy r#""radius":"1/8""# r#""radius":"0/1""# == some .invalidPolicy
#guard changedPolicy r#""second_moment":"9/32""# r#""second_moment":"-9/32""# == some .invalidPolicy
#guard riskRefusal requestText (riskText.replace r#""failure_upper":"9/256""# r#""failure_upper":"1/32""#) ==
  some .boundMismatch
#guard riskRefusal requestText closedText == some .reportRejected
#guard observedRefusal observedRequest riskText == some .reportRejected

private def firstReceipt : String :=
  r#"{"bytes":62,"sha256":"sha256:704f231c8babdce49fd2022d99a7e4e739e3722a025676ecba270c7ebc8e80c6"}"#
private def secondReceipt : String :=
  r#"{"bytes":72,"sha256":"sha256:5da018f185f40fb8901f80c29365439da93367010ef545dd5a5136cf8941ab23"}"#
private def secondDraw := r#",{"lower":"0/1","ordinal":1,"original":"# ++ secondReceipt ++ r#","upper":"0/1"}"#

#guard observedRefusal observedRequest (closedText.replace secondDraw "") == some .drawMismatch
#guard observedRefusal observedRequest (closedText.replace secondReceipt firstReceipt) == some .drawMismatch
#guard observedRefusal observedRequest (closedText.replace r#""ordinal":1"# r#""ordinal":0"#) ==
  some .drawMismatch
#guard observedRefusal observedRequest (closedText.replace r#""upper":"3/2""# r#""upper":"1/1""#) ==
  some .drawMismatch
#guard observedRefusal observedRequest (emptyText.replace r#""interval":"empty""#
    r#""interval":{"lower":"1/1","upper":"1/1"}"#) == some .intervalMismatch
#guard observedRefusal observedRequest (closedText.replace r#""interval":{"lower":"1/4","upper":"1/1"}"#
    r#""interval":{"lower":"1/8","upper":"1/1"}"#) == some .intervalMismatch
#guard observedRefusal observedRequest (closedText.replace r#""interval":"# r#""target_covered":true,"interval":"#) ==
  some .reportRejected

private def importanceTicket : AdaptiveRiskUse.Ticket :=
  ⟨⟨⟨"sha256:993c1bc40990f6745608745dd84213defabd64b59524b24d8133ac3e0c155e6d", 128⟩, ⟨"sha256:7f2191dffb5085de1ccbe22ed3431945ed8bf672576cae93613198f3be0178ab", 812⟩, 9 / 256⟩,
    .importance selected.count exactScope.targetLaw exactScope.proposalLaw exactScope.event
      exactScope.densityWarrant exactScope.momentWarrant exactScope.enclosureRule⟩

private theorem original_failure_measurable : MeasurableSet interpreted.failure := by
  have draw (i : Fin 512) : Measurable ((eventDensity (1 / 16)).draw i) :=
    (eventDensity (1 / 16)).weight_measurable.comp (measurable_pi_apply i)
  have lower : Measurable (ImportanceMoment.numericalLower (n := 512) (eventDensity (1 / 16)).draw (selected.radius : ℝ)) := by
    unfold ImportanceMoment.numericalLower
    fun_prop
  have upper : Measurable (ImportanceMoment.numericalUpper (n := 512) (eventDensity (1 / 16)).draw (selected.radius : ℝ)) := by
    unfold ImportanceMoment.numericalUpper
    fun_prop
  exact ((measurableSet_le (measurable_const.max lower) measurable_const).inter
    (measurableSet_le measurable_const (measurable_const.min upper))).compl

theorem original_importance_bounds_the_adaptive_ticket :
    Risk.Bound (Importance.samples proposal 512) interpreted.failure (9 / 256 : ℝ) := by
  let witness : AdaptiveRiskUse.ImportanceWarrant (Ξ := ℝ)
      importanceTicket (Importance.samples proposal 512) interpreted.failure :=
    { requestBytes := raw requestText
      reportBytes := raw riskText
      limits := limits
      certificate := checked
      meaning := interpreted
      exact_method := rfl
      exact_warrant_size := by decide +kernel
      samples := id
      sample_law := MeasurePreserving.id _
      failure_measurable := original_failure_measurable
      exact_event := rfl
      charged_risk := le_rfl }
  have bound := witness.bound
  simpa only [importanceTicket, Rat.cast_div, Rat.cast_ofNat] using bound

#print axioms original_importance_bounds_the_adaptive_ticket
#print axioms continuous_original_risk
#print axioms realized_closed_report_excludes_the_true_target
#print axioms independent_observed_weights

end GeoLean.ImportanceMomentFixture
