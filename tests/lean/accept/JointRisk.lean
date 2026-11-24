import GeoLean.Statistics.JointRisk
import GeoLean.Statistics.JointRiskProfileSource
import GeoLean.Statistics.AdaptiveCompositionSource

namespace GeoLean.JointRiskFixture

open MeasureTheory ProbabilityTheory
open scoped BigOperators unitInterval
open GeoLean.Statistics
open GeoLean.Statistics.JointCalibration GeoLean.Statistics.JointRisk
open GeoLean.Statistics.AdaptiveCompositionSource

private def below (q : ℝ) : Set I := {u | (u : ℝ) ≤ q}

private theorem below_measurable (q : ℝ) : MeasurableSet (below q) :=
  measurableSet_le measurable_subtype_coe measurable_const

private theorem below_mass (q : ℝ) (nonnegative : 0 ≤ q) (small : q ≤ 1) :
    law.measure.real (below q) = q :=
  GeoLean.Statistics.UniformUnit.threshold_mass q nonnegative small

private theorem interval_mass {a b : ℝ} (lo : 0 ≤ a) (ordered : a ≤ b) (hi : b ≤ 1) :
    law.measure.real (below b \ below a) = b - a := by
  letI := law.isProbability
  have included : below a ⊆ below b := fun _ h => h.trans ordered
  rw [measureReal_diff included (below_measurable a), below_mass b (lo.trans ordered) hi,
    below_mass a lo (ordered.trans hi)]

private noncomputable def choose (u : I) : Option Bool :=
  if (u : ℝ) ≤ 1/32 then none else if (u : ℝ) ≤ 1/2 then some false else some true

private theorem refusal_set : {u | choose u = none} = below (1/32) := by
  ext u
  change choose u = none ↔ (u : ℝ) ≤ 1/32
  unfold choose
  split_ifs <;> simp_all

private theorem choice_fibers (choice : Option Bool) : MeasurableSet {u | choose u = choice} := by
  cases choice with
  | none =>
    rw [refusal_set]
    exact below_measurable _
  | some branch =>
    cases branch with
    | false =>
      have equality : {u | choose u = some false} = below (1/2) \ below (1/32) := by
        ext u
        change choose u = some false ↔ (u : ℝ) ≤ 1/2 ∧ ¬ (u : ℝ) ≤ 1/32
        unfold choose
        split_ifs <;> simp_all
      rw [equality]
      exact (below_measurable _).diff (below_measurable _)
    | true =>
      have equality : {u | choose u = some true} = (below (1/2))ᶜ := by
        ext u
        change choose u = some true ↔ ¬ (u : ℝ) ≤ 1/2
        unfold choose
        split_ifs <;> (simp_all; try linarith)
      rw [equality]
      exact (below_measurable _).compl

private noncomputable def numerical : Event I := ⟨(below (1/16))ᶜ, (below_measurable _).compl⟩

private noncomputable def plan : Plan I Bool where
  numerical := numerical
  sampling := prediction
  execution := execution
  family := calibrationSequence
  time := fun _ => stopping
  timeFibers := fun _ => stopping_fibers
  choose := choose
  choiceFibers := choice_fibers

private noncomputable def budget : Budget Bool := ⟨1/16, 1/4, 1/16, fun _ => 1/8, 1/32⟩

private theorem evidence : Evidence law plan budget where
  numerical := ⟨by
    change law.measure.real ((below (1/16))ᶜ)ᶜ ≤ 1/16
    rw [compl_compl, below_mass _ (by norm_num) (by norm_num)]⟩
  sampling := ⟨le_of_eq prediction_bad_mass⟩
  execution := ⟨le_of_eq execution_bad_mass⟩
  calibration := calibration_time_uniform
  selection := ⟨by
    change law.measure.real {u | choose u = none} ≤ 1/32
    rw [refusal_set, below_mass _ (by norm_num) (by norm_num)]⟩

theorem five_channel_coverage : 11/32 ≤ law.measure.real plan.success := by
  have paid := GeoLean.Statistics.JointRisk.coverage evidence
  have channels : (Finset.univ : Finset Channel) =
      {.numerical, .sampling, .execution, .calibration, .selection} := by decide +kernel
  have charge : budget.total = 21/32 := by
    rw [Budget.total, channels]
    simp (config := { decide := true }) [Finset.sum_insert, Budget.risk, budget]
    norm_num
  rw [charge] at paid
  norm_num at paid
  exact paid

private theorem upper_tail_mass : law.measure.real (below (7/8))ᶜ = 1/8 := by
  letI := law.isProbability
  have sums := measureReal_add_measureReal_compl (μ := law.measure) (below_measurable (7/8))
  rw [below_mass _ (by norm_num) (by norm_num), measureReal_univ_eq_one] at sums
  linarith

private theorem tails_disjoint (a : ℝ) : Disjoint (below (1/8) \ below a) (below (7/8))ᶜ := by
  refine Set.disjoint_left.mpr ?_
  intro u low high
  have lo : (u : ℝ) ≤ 1/8 := low.1
  exact high (lo.trans (by norm_num : (1/8 : ℝ) ≤ 7/8))

theorem selected_calibration_mass : law.measure.real plan.selectedCalibration.bad = 7/32 := by
  letI := law.isProbability
  have selected : plan.selectedCalibration.bad =
      (below (1/8) \ below (1/32)) ∪ (below (7/8))ᶜ := by
    ext u
    change u ∉ (plan.calibrated (choose u)).good ↔
      ((u : ℝ) ≤ 1/8 ∧ ¬ (u : ℝ) ≤ 1/32) ∨ ¬ (u : ℝ) ≤ 7/8
    by_cases early : (u : ℝ) ≤ 1/32
    · have small : (u : ℝ) ≤ 7/8 := by linarith
      rw [show choose u = none by rw [choose, if_pos early]]
      change (¬ True) ↔ _
      tauto
    · by_cases half : (u : ℝ) ≤ 1/2
      · have small : (u : ℝ) ≤ 7/8 := by linarith
        rw [show choose u = some false by rw [choose, if_neg early, if_pos half]]
        change ¬ (1/8 < (u : ℝ)) ↔ _
        rw [not_lt]
        tauto
      · have large : ¬ (u : ℝ) ≤ 1/8 := by linarith
        rw [show choose u = some true by rw [choose, if_neg early, if_neg half]]
        change ¬ ((u : ℝ) ≤ 7/8) ↔ _
        tauto
  rw [selected, measureReal_union (tails_disjoint _) (below_measurable _).compl,
    interval_mass (by norm_num) (by norm_num) (by norm_num), upper_tail_mass]
  norm_num

theorem single_branch_risk_invalid : ¬ Risk.Bound law.measure plan.selectedCalibration.bad (1/8) := by
  intro claimed
  have excessive := claimed.bound
  rw [selected_calibration_mass] at excessive
  norm_num at excessive

private noncomputable def timeFamily (n : ℕ) : Event I := calibration (decide (n ≠ 0))

theorem fixed_time_risk (n : ℕ) : law.measure.real (timeFamily n).bad = 1/8 := by
  by_cases first : n = 0
  · simpa [timeFamily, first, law] using calibration_false_bad_mass
  · simpa [timeFamily, first, law] using calibration_true_bad_mass

theorem stopped_risk :
    law.measure.real (AdaptiveComposition.stop timeFamily stopping stopping_fibers).bad = 1/4 := by
  letI := law.isProbability
  have exactEvent : (AdaptiveComposition.stop timeFamily stopping stopping_fibers).bad =
      below (1/8) ∪ (below (7/8))ᶜ := by
    ext u
    change u ∉ (timeFamily (stopping u)).good ↔ (u : ℝ) ≤ 1/8 ∨ ¬ (u : ℝ) ≤ 7/8
    by_cases half : (u : ℝ) ≤ 1/2
    · have small : (u : ℝ) ≤ 7/8 := by linarith
      rw [stopping, if_pos half]
      change ¬ (1/8 < (u : ℝ)) ↔ _
      rw [not_lt]
      tauto
    · have large : ¬ (u : ℝ) ≤ 1/8 := by linarith
      rw [stopping, if_neg half]
      change ¬ ((u : ℝ) ≤ 7/8) ↔ _
      tauto
  have disjoint : Disjoint (below (1/8)) (below (7/8))ᶜ :=
    Set.disjoint_left.mpr fun _ lo hi => hi (lo.trans (by norm_num : (1/8 : ℝ) ≤ 7/8))
  rw [exactEvent, measureReal_union disjoint (below_measurable _).compl,
    below_mass _ (by norm_num) (by norm_num), upper_tail_mass]
  norm_num

open GeoLean.General (SourceIndex)
open GeoLean.Wire

set_option maxRecDepth 28000
set_option maxHeartbeats 16000000

private def profileRequest := include_str "../../fixtures/joint_risk_profile/request.json"
private def profileReport := include_str "../../fixtures/joint_risk_profile/report.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 8192}

private def candidateOriginal : SourceIndex :=
  ⟨"sha256:d45389719122dc2d90c55a3996782be7b1b65b35891ef70d76e8951eb30376a9", 71⟩
private def lawOriginal : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩
private def procedureOriginal : SourceIndex :=
  ⟨"sha256:e4ced8afc825a280de14946fd054e5d4cff2cf3011f86952d728cb00c21691ad", 109⟩
private def selectorOriginal : SourceIndex :=
  ⟨"sha256:8404ff803dca55bf71e63ea80d84ca1fd4c43515ec333c11b3f53a8484e5a480", 90⟩
private def numericalEvent : SourceIndex :=
  ⟨"sha256:869ce0371e27012853a2931fd910ad5cbff5e2f460d479f3a0ec0fe2d782321a", 77⟩
private def numericalWarrant : SourceIndex :=
  ⟨"sha256:a394feb69ab70fb0739e2ea42f55f9db2022fffdb4a1187138665095dee97740", 152⟩
private def numericalRow : JointRiskProfile.Direct := ⟨numericalEvent, numericalWarrant, 1/16⟩
private def samplingEvent : SourceIndex :=
  ⟨"sha256:f910de8449a7c1386b38d0685f12bd4f21baf017a3d0dcff110595aa8384ad24", 75⟩
private def samplingWarrant : SourceIndex :=
  ⟨"sha256:2494bbe0e90ae1e5e0b5c9f38d1f0e3ea12106cef8038ac0b5f51288f0ad26f2", 151⟩
private def samplingRow : JointRiskProfile.Direct := ⟨samplingEvent, samplingWarrant, 1/4⟩
private def executionEvent : SourceIndex :=
  ⟨"sha256:a8054d2d97a02a535a6872278ef731335d7d175deaf2e260de25b2cba15d34e9", 77⟩
private def executionWarrant : SourceIndex :=
  ⟨"sha256:fb4f977bc117451f5df7c2fac9b1820540c3c375f19f23c95a87b5279927ce55", 152⟩
private def executionRow : JointRiskProfile.Direct := ⟨executionEvent, executionWarrant, 1/16⟩
private def selectionEvent : SourceIndex :=
  ⟨"sha256:262eace83477e51dd183d003af5254eb55e0272695a102c987da8c1c43847c0f", 91⟩
private def selectionWarrant : SourceIndex :=
  ⟨"sha256:e3846c2f19ac06dcfe5ffb2c54299b8f5b239a6f7f99f7b6e0616945b3f0e8f4", 152⟩
private def selectionRow : JointRiskProfile.Direct := ⟨selectionEvent, selectionWarrant, 1/32⟩
private def filtrationOriginal : SourceIndex :=
  ⟨"sha256:d6428ea97abc4463d2bb298e215a6fb7d4bb9367240913ad9a15a90d5e425b0f", 84⟩
private def stopOriginal : SourceIndex :=
  ⟨"sha256:8a75b231202cbedf83e1390aafdb9be95da55a262c4fa51a0d7083363acf1c68", 178⟩
private def leftBranch : SourceIndex :=
  ⟨"sha256:9be1387b9c35768d41b231863072a3418fce311ed25d05b3cceab1ba3b8b9d5c", 67⟩
private def leftFamily : SourceIndex :=
  ⟨"sha256:c912fff6e951bfd7b8fe2fa3ef5967bfe8c7499baf1f38a1b7017cc1c5877238", 74⟩
private def leftWarrant : SourceIndex :=
  ⟨"sha256:5cbd1d163a4e230c2c0dd1ee65fa5f507feda3f2232a3054b68182db3924e225", 168⟩
private def rightBranch : SourceIndex :=
  ⟨"sha256:ba585e8e5060d8a116c434c637bd90c09e548849e64fb5f396251cf035de7e4e", 68⟩
private def rightFamily : SourceIndex :=
  ⟨"sha256:12551c382d74ea55be367a43b16be350697cd32bfd152f4f58e84a878d5c61d1", 73⟩
private def rightWarrant : SourceIndex :=
  ⟨"sha256:1ab65866eb22a5d94b4acea752fe0c96e9b0d0fbf0334820c295bc19c4b45189", 168⟩

private def profileScope : JointRiskProfile.Scope := ⟨candidateOriginal, lawOriginal, procedureOriginal, selectorOriginal⟩
private def leftRow : JointRiskProfile.Calibration := ⟨leftBranch, leftFamily, filtrationOriginal, stopOriginal, leftWarrant, 1/8⟩
private def rightRow : JointRiskProfile.Calibration := ⟨rightBranch, rightFamily, filtrationOriginal, stopOriginal, rightWarrant, 1/8⟩
private def profileDeclaration : JointRiskProfile.Declaration :=
  ⟨profileScope, numericalRow, samplingRow, executionRow, selectionRow, [leftRow, rightRow], 21 / 32⟩

private def profileResult : JointRiskProfileSource.Report := ⟨profileDeclaration, 21 / 32, 11 / 32⟩

private def profileCertificate : JointRiskProfileSource.OriginalCertificate (raw profileRequest) (raw profileReport) limits :=
  ⟨profileDeclaration, profileResult, by decide +kernel, by decide +kernel, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

theorem original_five_channel_report_is_admitted :
    (JointRiskProfileSource.replay (raw profileRequest) (raw profileReport) limits).toOption.isSome = true :=
  JointRiskProfileSource.replay_admitted_iff.mpr
    ⟨profileCertificate.selected, profileCertificate.report, profileCertificate.original_request,
      profileCertificate.original_report, profileCertificate.exact_scope, profileCertificate.valid,
      profileCertificate.failure_exact, profileCertificate.coverage_exact⟩

private def acceptsProfile : Bool :=
  match JointRiskProfileSource.replay (raw profileRequest) (raw profileReport) limits with
  | .ok checked => decide (checked.selected = profileDeclaration ∧ checked.report = profileResult)
  | .error _ => false

#guard acceptsProfile

private def fullInformation : Filtration ℕ (inferInstance : MeasurableSpace I) := ⊤

private theorem profile_legal_stop : IsStoppingTime fullInformation stopping :=
  isStoppingTime_of_measurableSet_eq fun n => stopping_fibers n

private noncomputable def profileChoose (u : I) : Option (JointRiskProfile.Index profileDeclaration) :=
  (choose u).map finTwoEquiv.symm

private theorem profile_choice_fibers (index : Option (JointRiskProfile.Index profileDeclaration)) :
    MeasurableSet {u | profileChoose u = index} := by
  let source := index.map finTwoEquiv
  have image : source.map finTwoEquiv.symm = index := by cases index <;> simp [source]
  have sameSet : {u | profileChoose u = index} = {u | choose u = source} := by
    ext u
    change (choose u).map finTwoEquiv.symm = index ↔ choose u = source
    rw [← image]
    exact (Option.map_injective finTwoEquiv.symm.injective).eq_iff
  rw [sameSet]
  exact choice_fibers source

private theorem profile_branch_risk : ∀ index : JointRiskProfile.Index profileDeclaration,
    (profileDeclaration.branch index).risk = 1 / 8 := by decide +kernel

private noncomputable def profileMeaning : JointRiskProfile.Interpretation I profileDeclaration where
  originals := profileScope
  exact_scope := rfl
  law := law
  numerical := ⟨numericalRow, rfl, numerical, by
    simpa only [profileDeclaration, plan, budget, numericalRow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using evidence.numerical⟩
  sampling := ⟨samplingRow, rfl, prediction, by
    simpa only [profileDeclaration, plan, budget, samplingRow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using evidence.sampling⟩
  execution := ⟨executionRow, rfl, execution, by
    simpa only [profileDeclaration, plan, budget, executionRow, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using evidence.execution⟩
  calibration := fun index =>
    ⟨profileDeclaration.branch index, rfl, calibrationSequence (finTwoEquiv index), fullInformation, stopping,
      profile_legal_stop, by
        simpa only [profile_branch_risk, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
          calibration_time_uniform (finTwoEquiv index)⟩
  selection :=
    ⟨selectionRow, rfl, profileChoose, profile_choice_fibers, by
      simpa only [profileDeclaration, plan, budget, selectionRow, profileChoose, Option.map_eq_none_iff, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        using evidence.selection⟩

theorem original_five_channel_probability_bounds :
    law.measure.real profileMeaning.plan.successᶜ ≤ (21 / 32 : ℝ) ∧
      (11 / 32 : ℝ) ≤ law.measure.real profileMeaning.plan.success := by
  have covered := profileCertificate.conditional_coverage profileMeaning
  simpa only [profileCertificate, profileResult, Rat.cast_div, Rat.cast_ofNat] using covered

theorem original_selector_refusal_is_retained :
    (0 : I) ∈ profileMeaning.plan.successᶜ := by
  apply profileMeaning.declined_is_failure
  change (choose (0 : I)).map finTwoEquiv.symm = none
  rw [choose, if_pos (show ((0 : I) : ℝ) ≤ 1 / 32 by norm_num)]
  rfl

theorem original_selects_registered_left_branch :
    profileMeaning.selection.choose (⟨1 / 2, by norm_num⟩ : I) = some (finTwoEquiv.symm false) := by
  change (choose (⟨1 / 2, by norm_num⟩ : I)).map finTwoEquiv.symm = some (finTwoEquiv.symm false)
  rw [choose, if_neg (show ¬ (1 / 2 : ℝ) ≤ 1 / 32 by norm_num), if_pos le_rfl]
  rfl

private def profileRefusal (request report : String) : Option JointRiskProfileSource.Failure :=
  match JointRiskProfileSource.replay (raw request) (raw report) limits with
  | .ok _ => none
  | .error error => some error

private def jointChangeBoth (original replacement : String) : Option JointRiskProfileSource.Failure :=
  profileRefusal (profileRequest.replace original replacement) (profileReport.replace original replacement)

private def profileRefJson (source : SourceIndex) : String :=
  "{\"bytes\":" ++ toString source.bytes ++ ",\"sha256\":\"" ++ source.digest ++ "\"}"

private def calibrationJson (branch family warrant : SourceIndex) : String :=
  r#"{"branch":"# ++ profileRefJson branch ++ r#","event_family":"# ++ profileRefJson family ++
  r#","filtration":"# ++ profileRefJson filtrationOriginal ++ r#","risk":"1/8","stop_rule":"# ++
  profileRefJson stopOriginal ++ r#","warrant":"# ++ profileRefJson warrant ++ "}"

private def orderedCalibration := calibrationJson leftBranch leftFamily leftWarrant ++ "," ++
  calibrationJson rightBranch rightFamily rightWarrant

#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson candidateOriginal) (profileRefJson lawOriginal)) == some .scopeMismatch
#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson lawOriginal) (profileRefJson procedureOriginal)) == some .scopeMismatch
#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson procedureOriginal) (profileRefJson selectorOriginal)) == some .scopeMismatch
#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson selectorOriginal) (profileRefJson stopOriginal)) == some .scopeMismatch
#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson numericalEvent) (profileRefJson executionEvent)) == some .scopeMismatch
#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson samplingWarrant) (profileRefJson executionWarrant)) == some .scopeMismatch
#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson leftFamily) (profileRefJson rightFamily)) == some .scopeMismatch
#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson filtrationOriginal) (profileRefJson stopOriginal)) == some .scopeMismatch
#guard profileRefusal profileRequest
  (profileReport.replace (profileRefJson stopOriginal) (profileRefJson filtrationOriginal)) == some .scopeMismatch
#guard profileRefusal profileRequest (profileReport.replace orderedCalibration
  (calibrationJson rightBranch rightFamily rightWarrant ++ "," ++ calibrationJson leftBranch leftFamily leftWarrant)) ==
  some .scopeMismatch
#guard jointChangeBoth (profileRefJson rightBranch) (profileRefJson leftBranch) == some .invalidPlan
#guard jointChangeBoth orderedCalibration "" == some .invalidPlan
#guard jointChangeBoth r#""maximum_risk":"21/32""# r#""maximum_risk":"1/2""# == some .invalidPlan
#guard jointChangeBoth r#""maximum_risk":"21/32""# r#""maximum_risk":"2/1""# == some .invalidPlan
#guard jointChangeBoth r#""risk":"1/8""# r#""risk":"-1/8""# == some .invalidPlan
#guard profileRefusal profileRequest
  (profileReport.replace r#""failure_upper":"21/32""# r#""failure_upper":"1/2""#) == some .failureMismatch
#guard profileRefusal profileRequest
  (profileReport.replace r#""success_lower":"11/32""# r#""success_lower":"1/2""#) == some .coverageMismatch
#guard profileRefusal profileRequest
  (profileReport.replace r#""selection":"# r#""unaccounted_selection":"#) == some .reportRejected
#guard profileRefusal profileRequest
  (profileReport.replace r#""stop_rule":"# r#""fixed_time_warrant":"#) == some .reportRejected
#guard profileRefusal profileRequest
  (profileReport.replace r#""failure_upper":"# r#""observed_success":true,"failure_upper":"#) == some .reportRejected
#guard profileRefusal profileRequest
  (profileReport.replace r#""success_lower":"# r#""actual_study_sampling":"proved","success_lower":"#) == some .reportRejected
#guard profileRefusal profileReport profileReport == some .requestRejected

#print axioms original_five_channel_report_is_admitted
#print axioms original_five_channel_probability_bounds
#print axioms original_selector_refusal_is_retained
#print axioms original_selects_registered_left_branch

#print axioms five_channel_coverage
#print axioms selected_calibration_mass
#print axioms single_branch_risk_invalid
#print axioms fixed_time_risk
#print axioms stopped_risk

end GeoLean.JointRiskFixture
