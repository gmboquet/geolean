import GeoLean.Statistics.JointProxyStudySource
import GeoLean.Statistics.UniformUnit

namespace GeoLean.JointProxyStudyFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics
open JointProxyInference JointProxyStudySource
open GeoLean.Wire MeasureTheory Set
open scoped unitInterval

set_option maxRecDepth 60000
set_option maxHeartbeats 30000000

private def sharedRequest := include_str "../../fixtures/joint_proxy_study/shared-request.json"
private def sharedReport := include_str "../../fixtures/joint_proxy_study/shared-report.json"
private def conflictRequest := include_str "../../fixtures/joint_proxy_study/conflict-request.json"
private def conflictReport := include_str "../../fixtures/joint_proxy_study/conflict-report.json"
private def raw (text : String) := text.toUTF8.data.toList
private def limits : Limits := {bytes := 16384}

private def studyOriginal : SourceIndex :=
  ⟨"sha256:4fdd1790cd6dc676380b31f31c7ef80de60e2c5a378851d130c52585650e2b22", 80⟩

private def candidateOriginal : SourceIndex :=
  ⟨"sha256:ccb2cd172b234c71a8ba3d502dbbea1007d944160f69b3e5aadff219465354b6", 79⟩

private def lawOriginal : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩

private def procedureOriginal : SourceIndex :=
  ⟨"sha256:2868318df2061af6f0b8b674dfbffc5703f4195c0f64bf89668f3af8664f7327", 117⟩

private def selectorOriginal : SourceIndex :=
  ⟨"sha256:56de6d53dfcf1f7a75491fc9e07ca52fe7226ed9e13ce56e60ef4e5ae6190a9d", 132⟩

private def conflictStudy : SourceIndex :=
  ⟨"sha256:f8603f6f9b5e0c242e06a0dc32e667794774fdbaab28123d4549a4c2fb874545", 79⟩

private def selectedScope : Scope :=
  ⟨studyOriginal, candidateOriginal, lawOriginal, procedureOriginal, selectorOriginal⟩

private def developmentArchive : SourceIndex :=
  ⟨"sha256:b53436353b6dfb39ce14230244fe9097a9bf15de4f48dd8c58e07fb553297d37", 62⟩

private def developmentSpecimen : SourceIndex :=
  ⟨"sha256:0b70a706db7dd08b9954bc7c72bb77194c0319c2edbfd71b814e2984bd12bafe", 63⟩

private def developmentSite : SourceIndex :=
  ⟨"sha256:a03fb2cdbca7bce2f0fc67d5596663d696aa13c0d12df3df480c0296ece105bf", 59⟩

private def development : Origin :=
  ⟨developmentArchive, developmentSpecimen, developmentSite⟩

private def originAArchive : SourceIndex :=
  ⟨"sha256:40b33a06d80e7bb204584511bee28ae76e11e405ea2e4c1b9f2eb215eb5b84e2", 52⟩

private def originASpecimen : SourceIndex :=
  ⟨"sha256:51913b7c37ecb9260f8a323a50ecde2d03917ad290fef1a982cd705f4fc060cf", 53⟩

private def originASite : SourceIndex :=
  ⟨"sha256:8afa6d50232e6b918bf8ce161634ca43360d0cfc5f1201dc587658dd1def2a53", 49⟩

private def originA : Origin :=
  ⟨originAArchive, originASpecimen, originASite⟩

private def originBArchive : SourceIndex :=
  ⟨"sha256:2b70bee7e7d7aaf22afcc99cfabb91f8b188b6f6c0abff5e3419325cce9f39b8", 52⟩

private def originBSpecimen : SourceIndex :=
  ⟨"sha256:a4cb30de0e3a95545e5ca999ebc463b122ff69f2f55440831472d5408451f91c", 53⟩

private def originBSite : SourceIndex :=
  ⟨"sha256:953b0edffbf8252d1c5e3ec203efbc9ff78a155e5a18d7c7633d5d88aa730a3c", 49⟩

private def originB : Origin :=
  ⟨originBArchive, originBSpecimen, originBSite⟩

private def sharedChronology : SourceIndex :=
  ⟨"sha256:9ef10213133e6fd63596bbe722911703982c26de5d9dc221214d5d5933ef6adf", 51⟩

private def sharedCalibration : SourceIndex :=
  ⟨"sha256:d6b68b9dd75349ec32ec57632946b8a0dcfdb3253ceacbc36dac981a3e1eb3db", 49⟩

private def sharedForcing : SourceIndex :=
  ⟨"sha256:71a524e2fc3041b5c777399b6452671e2441510531a5a7ce198c919e2be992b5", 51⟩

private def sharedAncestry : SourceIndex :=
  ⟨"sha256:96dafcca1b01e054affe45e72fdb62ecb999971f08883bbb7415c6230372068e", 59⟩

private def instrument : SourceIndex :=
  ⟨"sha256:37e4da213d850f3383670c1d9dbe560adb68b6d2f34859ed07b8c05f245fb870", 52⟩

private def unitA : SourceIndex :=
  ⟨"sha256:e43e255d05229af2fd80b480499ddf873e39dac8c86fbc86819ccaf9ec578419", 362⟩

private def unitB : SourceIndex :=
  ⟨"sha256:ddd5dd932f053d191489aeaba7a12b5a6016895e109e555a3e5406c26ae3df82", 362⟩

private def earlyEvent : SourceIndex :=
  ⟨"sha256:b8f4286bc191975038dd4b359e5d4dfd904914b7a4f06c508effadc6c37a2843", 53⟩

private def earlyWarrant : SourceIndex :=
  ⟨"sha256:3f5caa2de8c659d6a100ab0a0770e22403879387ae0aaf04d1bdd1fcfaa8bc39", 159⟩

private def earlyMarginal : DependentRiskSource.Marginal :=
  ⟨earlyEvent, earlyWarrant, 1/4⟩

private def lateEvent : SourceIndex :=
  ⟨"sha256:33a6fb326504679c56a4389a8e9f4a62d9967f8e566088fbf150895dcc545bfe", 54⟩

private def lateWarrant : SourceIndex :=
  ⟨"sha256:7d70f13006831a8cbbdad818278dd4bfc2f328f4abd4af9ab5c3d5738b8132c8", 160⟩

private def lateMarginal : DependentRiskSource.Marginal :=
  ⟨lateEvent, lateWarrant, 1/20⟩

private def row1Proxy : SourceIndex :=
  ⟨"sha256:ab273f4befa26d89e4f9f29601a17dddf50aaafdfbb95f39e38219afc4d4aad9", 46⟩

private def row1Dating : SourceIndex :=
  ⟨"sha256:d9d9d80baa0769bedbd7236a498f06bb31abd3814ccd2648fa6000cb73e2d635", 80⟩

private def row1Product : SourceIndex :=
  ⟨"sha256:10440ecbb374faf97e37b4d0a60a32f1c67da82d23aee2dc8227d816707e629a", 1055⟩

private def row1Transfer : SourceIndex :=
  ⟨"sha256:d7ec9d29747629187aaded0a9c662b0ae5c6ac794bdaa1453c129dcc123af73c", 329⟩

private def row1Observation : SourceIndex :=
  ⟨"sha256:d77ab9e87cb30f8273365e987dfa5d3579af2d5a2f3893516bfc47150564b905", 221⟩

private def row1ProductValue : Product :=
  ⟨row1Product, ⟨originA, row1Proxy, row1Dating, sharedChronology, sharedCalibration, sharedForcing, sharedAncestry⟩, unitA⟩

private def row1 : Row :=
  ⟨row1ProductValue, row1Transfer, row1Observation, instrument, ⟨⟨0/1, 1/1⟩, 2/1, 0/1, 1/20, 1/20, 1/40, 0/1⟩, .range ⟨121 / 800, 21 / 10⟩, [earlyEvent]⟩

private def row2Proxy : SourceIndex :=
  ⟨"sha256:b1bbd06a0d55f62d56c0eb4445fc1c6790feeec7d5cdd83dad3e01abf231095b", 46⟩

private def row2Dating : SourceIndex :=
  ⟨"sha256:036f18848cbcf338efa94adf531dbd24f3ddb7dc95c4bed6e107bea1461dd45f", 82⟩

private def row2Product : SourceIndex :=
  ⟨"sha256:d0d6254d77fc5a73edb94584e47fdb0528124b16d1a87cc54d24946437e7929c", 1055⟩

private def row2Transfer : SourceIndex :=
  ⟨"sha256:203f2b36c017c6c03850a555334641461a639b7dddf674910400f4a25dfbb085", 332⟩

private def row2Observation : SourceIndex :=
  ⟨"sha256:1cd7a9f4096d5de400aabbccfc7864fb0a64ed462d9378dcb6a69e734bb3893a", 198⟩

private def row2ProductValue : Product :=
  ⟨row2Product, ⟨originA, row2Proxy, row2Dating, sharedChronology, sharedCalibration, sharedForcing, sharedAncestry⟩, unitA⟩

private def row2 : Row :=
  ⟨row2ProductValue, row2Transfer, row2Observation, instrument, ⟨⟨0/1, 19/20⟩, -1/1, 1/1, 1/20, 1/20, 1/40, 0/1⟩, .atMost (129 / 160), [earlyEvent, lateEvent]⟩

private def row3Proxy : SourceIndex :=
  ⟨"sha256:2b72073251f7157402b0d35b1212b2a2088057f415e35783520984f1c20243ab", 46⟩

private def row3Dating : SourceIndex :=
  ⟨"sha256:d9d9d80baa0769bedbd7236a498f06bb31abd3814ccd2648fa6000cb73e2d635", 80⟩

private def row3Product : SourceIndex :=
  ⟨"sha256:b8cc10cc9808b5a404168addd8523ca860b1c1b1938adfdb0654c40fa2827ed8", 1055⟩

private def row3Transfer : SourceIndex :=
  ⟨"sha256:8991b8f23f62ffe67befc522a8b1ea4a4a2188ba26cbd289dfadf3176380e5bf", 330⟩

private def row3Observation : SourceIndex :=
  ⟨"sha256:55b0ba1546119caaf715f13f8b6ea3021295cb1af642108d9243a7c128b4025c", 180⟩

private def row3ProductValue : Product :=
  ⟨row3Product, ⟨originB, row3Proxy, row3Dating, sharedChronology, sharedCalibration, sharedForcing, sharedAncestry⟩, unitB⟩

private def row3 : Row :=
  ⟨row3ProductValue, row3Transfer, row3Observation, instrument, ⟨⟨0/1, 1/1⟩, 1/1, -1/2, 1/20, 1/20, 1/40, 0/1⟩, .missing, []⟩

private def conflictObservation : SourceIndex :=
  ⟨"sha256:9f446d38346d6a59266e8e63806e210c6c354bdabb99f474f07c22a92cd6717c", 192⟩

private def conflictRow : Row :=
  {row1 with observationOriginal := conflictObservation, reading := .point 3}

private def firstAttempt : SourceIndex :=
  ⟨"sha256:0760c61641ae5f1caf216b2b3f8122170def1ec5a15f30b18529bf50767e658d", 160⟩

private def firstInference : SourceIndex :=
  ⟨"sha256:dd0de176721f056ea6b7c6c90a7cad4c94c63023ee12d56dff8cfff1142eaace", 265⟩

private def firstUse : Use :=
  ⟨firstAttempt, row1Product, firstInference⟩

private def secondAttempt : SourceIndex :=
  ⟨"sha256:c6607706eb4f8eebeadfdf92ab20acdebcf9bad763de9a9ce7b8fbdab2b6b0ca", 161⟩

private def secondInference : SourceIndex :=
  ⟨"sha256:8350e86ad7794c9b0033a5041ec22df7addfdc462ff8f59bc25bdaccafba1cda", 265⟩

private def secondUse : Use :=
  ⟨secondAttempt, row2Product, secondInference⟩

private def reuseAttempt : SourceIndex :=
  ⟨"sha256:0778c62ec9d0e3a3977b36d4361906b44c04c43a98362ac0da0a05158f4c4b12", 160⟩

private def reuseInference : SourceIndex :=
  ⟨"sha256:6eca8cd3f9218e447ae3a1bb353a0aabaa6ada24ed179d1a7b3ce66c13cfbebb", 265⟩

private def reuseUse : Use :=
  ⟨reuseAttempt, row1Product, reuseInference⟩

private def missingAttempt : SourceIndex :=
  ⟨"sha256:d524d2accc599f82780d70c3252a573eda5f0bab3cd5bcdb535f845089876c84", 162⟩

private def missingInference : SourceIndex :=
  ⟨"sha256:b2603ed53f7c1c30337538d347463b16021900d1c5f72feec95f4969bfc959ff", 265⟩

private def missingUse : Use :=
  ⟨missingAttempt, row3Product, missingInference⟩

private def roster : Roster :=
  ⟨selectedScope, [development], [row1.product, row2.product, row3.product],
    [firstUse, secondUse, reuseUse, missingUse]⟩

private def registeredRisk : DependentRiskSource.Declaration :=
  ⟨lawOriginal, [earlyEvent, earlyEvent, lateEvent], [earlyMarginal, lateMarginal], 3 / 10⟩

private def selected : Declaration :=
  ⟨roster, [row1, row2, row3], registeredRisk⟩

private def selectedConflict : Declaration :=
  ⟨{roster with originals := {selectedScope with study := conflictStudy}}, [conflictRow, row2, row3], registeredRisk⟩


private def projected1 : ResultRow :=
  ⟨row1Product, row1Transfer, row1Observation, .closed ⟨21 / 800, 2⟩⟩
private def projected2 : ResultRow :=
  ⟨row2Product, row2Transfer, row2Observation, .closed ⟨1 / 20, 149 / 160⟩⟩
private def projected3 : ResultRow :=
  ⟨row3Product, row3Transfer, row3Observation, .closed ⟨-1 / 2, 1 / 2⟩⟩
private def projectedConflict : ResultRow :=
  ⟨row1Product, row1Transfer, conflictObservation, .empty⟩
private def sharedExpected : Report :=
  ⟨selected, [projected1, projected2, projected3], 2, 1, 3 / 10, some reuseAttempt⟩
private def conflictExpected : Report :=
  ⟨selectedConflict, [projectedConflict, projected2, projected3], 2, 1, 3 / 10, none⟩

private def checked : OriginalCertificate (raw sharedRequest) (raw sharedReport) limits :=
  ⟨selected, sharedExpected, by decide +kernel, by decide +kernel, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

private def checkedConflict : OriginalCertificate (raw conflictRequest) (raw conflictReport) limits :=
  ⟨selectedConflict, conflictExpected, by decide +kernel, by decide +kernel, rfl, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, trivial⟩

private def accepts (request report : String) (expected : Report) : Bool :=
  match replay (raw request) (raw report) limits with
  | .ok actual => decide (actual.selected = expected.declaration ∧ actual.report = expected)
  | .error _ => false

#guard accepts sharedRequest sharedReport sharedExpected
#guard accepts conflictRequest conflictReport conflictExpected

private def earlyBad : Set I := {draw | (draw : ℝ) ≤ 1 / 4}
private def lateBad : Set I := {draw | (draw : ℝ) ≤ 19 / 20}ᶜ

private theorem early_measured : MeasurableSet earlyBad :=
  measurableSet_le measurable_subtype_coe measurable_const
private theorem late_measured : MeasurableSet lateBad :=
  (measurableSet_le measurable_subtype_coe measurable_const).compl

private theorem early_mass : UniformUnit.law.real earlyBad = 1 / 4 :=
  UniformUnit.threshold_mass _ (by norm_num) (by norm_num)

private theorem late_mass : UniformUnit.law.real lateBad = 1 / 20 := by
  let closed : Set I := {draw | (draw : ℝ) ≤ 19 / 20}
  have measured : MeasurableSet closed := measurableSet_le measurable_subtype_coe measurable_const
  have mass : UniformUnit.law.real closed = 19 / 20 := UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  have partition := measureReal_add_measureReal_compl (μ := UniformUnit.law) measured
  rw [measureReal_univ_eq_one, mass] at partition
  change UniformUnit.law.real closedᶜ = _
  linarith

private def resolve (source : SourceIndex) : Set I :=
  if source = earlyEvent then earlyBad else if source = lateEvent then lateBad else ∅
private theorem distinct_events : lateEvent ≠ earlyEvent := by decide +kernel

private noncomputable def riskMeaning : DependentRiskSource.Interpretation (Ω := I) registeredRisk where
  lawOriginal := lawOriginal
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  event := resolve
  measurable_events := by
    intro reference _
    unfold resolve
    split_ifs
    · exact early_measured
    · exact late_measured
    · exact MeasurableSet.empty
  marginals := by
    intro item admitted
    change item ∈ [earlyMarginal, lateMarginal] at admitted
    simp only [List.mem_cons, List.not_mem_nil, or_false] at admitted
    rcases admitted with rfl | rfl
    · exact ⟨by norm_num [earlyMarginal, resolve, early_mass]⟩
    · exact ⟨by norm_num [lateMarginal, resolve, distinct_events, late_mass]⟩

private noncomputable def rawSignal (reading : SourceIndex) (draw : I) : ℝ :=
  let ideal := if reading = row1Observation then 2 * (draw : ℝ)
    else if reading = row2Observation then 1 - (draw : ℝ) else (draw : ℝ) - 1 / 2
  ideal + 1 / 20 + (draw : ℝ) / 20 - (draw : ℝ) / 40

private noncomputable def world : SharedWorld I :=
  ⟨fun _ draw => (draw : ℝ), fun _ _ => 1 / 20, fun _ draw => (draw : ℝ) / 20,
    fun _ draw => -((draw : ℝ) / 40), fun _ _ => 0, rawSignal⟩

private theorem observation_distinct_21 : row2Observation ≠ row1Observation := by decide +kernel
private theorem observation_distinct_31 : row3Observation ≠ row1Observation := by decide +kernel
private theorem observation_distinct_32 : row3Observation ≠ row2Observation := by decide +kernel

private theorem forcing_bound (draw : I) : |(draw : ℝ) / 20| ≤ ((1 / 20 : ℚ) : ℝ) := by
  rw [abs_of_nonneg (by linarith [draw.property.1] : 0 ≤ (draw : ℝ) / 20)]
  norm_num
  linarith [draw.property.2]

private theorem ancestry_bound (draw : I) : |-((draw : ℝ) / 40)| ≤ ((1 / 40 : ℚ) : ℝ) := by
  rw [abs_neg, abs_of_nonneg (by linarith [draw.property.1] : 0 ≤ (draw : ℝ) / 40)]
  norm_num
  linarith [draw.property.2]

private theorem after_early {row : Row} (draw : I) (registered : earlyEvent ∈ row.failureOriginals)
    (safe : draw ∉ DependentRiskSource.eventUnion resolve row.failureOriginals) : 1 / 4 < (draw : ℝ) := by
  apply lt_of_not_ge
  intro early
  exact safe ⟨earlyEvent, registered, by simpa [resolve, earlyBad] using early⟩

private theorem before_late {row : Row} (draw : I) (registered : lateEvent ∈ row.failureOriginals)
    (safe : draw ∉ DependentRiskSource.eventUnion resolve row.failureOriginals) : (draw : ℝ) ≤ 19 / 20 := by
  by_contra beyond
  exact safe ⟨lateEvent, registered, by simpa [resolve, distinct_events, lateBad] using beyond⟩

private theorem first_row (draw : I)
    (safe : draw ∉ DependentRiskSource.eventUnion resolve row1.failureOriginals) :
    world.Admitted row1 draw := by
  have early := after_early draw (row := row1) (by simp [row1]) safe
  refine ⟨?_, ?_, by norm_num [world, row1], forcing_bound draw, ancestry_bound draw,
    by norm_num [world, row1], ?_⟩
  · norm_num [Band.Contains, SharedWorld.age, world, row1]
    exact draw.property
  · change (∀ q ∈ ([121 / 800] : List ℚ), (q : ℝ) ≤ rawSignal row1Observation draw) ∧
      (∀ q ∈ ([21 / 10] : List ℚ), rawSignal row1Observation draw ≤ (q : ℝ))
    simp only [List.mem_singleton, forall_eq]
    norm_num [rawSignal]
    constructor <;> linarith [draw.property.2]
  · norm_num [world, rawSignal, SharedWorld.signal, SharedWorld.age, Transfer.signal, row1]
    ring

private theorem second_row (draw : I)
    (safe : draw ∉ DependentRiskSource.eventUnion resolve row2.failureOriginals) :
    world.Admitted row2 draw := by
  have early := after_early draw (row := row2) (by simp [row2]) safe
  have late := before_late draw (row := row2) (by simp [row2]) safe
  refine ⟨?_, ?_, by norm_num [world, row2], forcing_bound draw, ancestry_bound draw,
    by norm_num [world, row2], ?_⟩
  · norm_num [Band.Contains, SharedWorld.age, world, row2]
    exact ⟨draw.property.1, late⟩
  · change (∀ q ∈ ([] : List ℚ), (q : ℝ) ≤ rawSignal row2Observation draw) ∧
      (∀ q ∈ ([129 / 160] : List ℚ), rawSignal row2Observation draw ≤ (q : ℝ))
    simp only [List.not_mem_nil, false_implies, implies_true, true_and, List.mem_singleton, forall_eq]
    norm_num [rawSignal, observation_distinct_21]
    linarith
  · norm_num [world, rawSignal, observation_distinct_21, SharedWorld.signal, SharedWorld.age, Transfer.signal, row2]
    ring

private theorem third_row (draw : I) : world.Admitted row3 draw := by
  refine ⟨?_, by simp [Reading.Contains, Reading.lower, Reading.upper, row3],
    by norm_num [world, row3], forcing_bound draw, ancestry_bound draw, by norm_num [world, row3], ?_⟩
  · norm_num [Band.Contains, SharedWorld.age, world, row3]
    exact draw.property
  · norm_num [world, rawSignal, observation_distinct_31, observation_distinct_32, SharedWorld.signal, SharedWorld.age,
      Transfer.signal, row3]
    ring

private noncomputable def meaning : Interpretation I selected where
  exactOriginals := selectedScope
  original_scope := rfl
  jointRisk := riskMeaning
  world := world
  row_admissible := by
    intro row member draw safe
    change row ∈ [row1, row2, row3] at member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact first_row draw safe
    · exact second_row draw safe
    · exact third_row draw

private def firstSelection : SelectedUse selected :=
  ⟨firstUse, by decide +kernel, row1, by decide +kernel, rfl⟩
private def reuseSelection : SelectedUse selected :=
  ⟨reuseUse, by decide +kernel, row1, by decide +kernel, rfl⟩
private def secondSelection : SelectedUse selected :=
  ⟨secondUse, by decide +kernel, row2, by decide +kernel, rfl⟩
private noncomputable def choose (draw : I) : Option (SelectedUse selected) :=
  if (draw : ℝ) ≤ 1 / 4 then some firstSelection
  else if (draw : ℝ) ≤ 1 / 2 then some reuseSelection else some secondSelection

theorem original_adaptive_projection_risk :
    UniformUnit.law.real (meaning.issuedFailure choose) ≤ (3 / 10 : ℝ) := by
  have result := (checked.conditional_selection_bound meaning choose).bound
  simpa only [checked, sharedExpected, meaning, riskMeaning, Rat.cast_div, Rat.cast_ofNat] using result

theorem originals_share_age_but_have_distinct_information :
    (∀ draw : I, world.age row1 draw = world.age row2 draw) ∧
      checked.report.enrolledUnits = 2 ∧ checked.report.informativeUnits = 1 :=
  ⟨world.shared_chronology rfl, rfl, rfl⟩

theorem conflict_retains_empty_result :
    checkedConflict.report.projections.head?.map ResultRow.projection = some .empty := rfl

theorem original_late_draw_misses_the_selected_projection :
    (1 : I) ∈ meaning.issuedFailure choose := by
  refine ⟨secondSelection, ?_, ?_⟩
  · rw [choose, if_neg (by norm_num), if_neg (by norm_num)]
  · change ¬ row2.projection.Contains (world.signal row2 (1 : I))
    have exact_band : row2.projection = .closed ⟨1 / 20, 149 / 160⟩ := by decide +kernel
    rw [exact_band]
    norm_num [Projection.Contains, Band.Contains, world, SharedWorld.signal, SharedWorld.age, Transfer.signal, row2]

private def refusal (request report : String) : Option Failure :=
  match replay (raw request) (raw report) limits with
  | .ok _ => none
  | .error error => some error

private def changeBoth (original replacement : String) : Option Failure :=
  refusal (sharedRequest.replace original replacement) (sharedReport.replace original replacement)

private def originalJson (source : SourceIndex) : String :=
  "{\"bytes\":" ++ toString source.bytes ++ ",\"sha256\":\"" ++ source.digest ++ "\"}"

private def originJson (origin : Origin) : String :=
  r#"{"archive":"# ++ originalJson origin.archive ++ r#","site":"# ++ originalJson origin.site ++
  r#","specimen":"# ++ originalJson origin.specimen ++ "}"

private def productJson (product : Product) (unit : SourceIndex) : String :=
  r#"{"lineage":{"calibration":"# ++ originalJson product.lineage.calibration ++
  r#","chronology":"# ++ originalJson product.lineage.chronology ++ r#","dating":"# ++ originalJson product.lineage.dating ++
  r#","forcing":"# ++ originalJson product.lineage.forcing ++ r#","model_ancestry":"# ++
  originalJson product.lineage.modelAncestry ++ r#","origin":"# ++ originJson product.lineage.origin ++
  r#","proxy_family":"# ++ originalJson product.lineage.proxyFamily ++ r#"},"original":"# ++ originalJson product.original ++
  r#","unit":"# ++ originalJson unit ++ "}"

private def useJson (use : Use) : String :=
  r#"{"attempt":"# ++ originalJson use.attempt ++ r#","inference":"# ++ originalJson use.inference ++
  r#","product":"# ++ originalJson use.product ++ "}"

private def expectedThirdResult : String :=
  r#"{"observation":"# ++ originalJson row3Observation ++ r#","product":"# ++ originalJson row3Product ++
  r#","projection":{"lower":"-1/2","upper":"1/2"},"transfer":"# ++ originalJson row3Transfer ++ "}"

#guard changeBoth (productJson row2.product unitA) (productJson row2.product unitB) == some .invalidDeclaration
#guard changeBoth (originalJson developmentArchive) (originalJson originAArchive) == some .invalidDeclaration
#guard changeBoth (originalJson developmentSpecimen) (originalJson originASpecimen) == some .invalidDeclaration
#guard changeBoth (originalJson row2Product) (originalJson row1Product) == some .invalidDeclaration
#guard changeBoth (originalJson firstAttempt) (originalJson reuseAttempt) == some .invalidDeclaration
#guard changeBoth (useJson firstUse) (useJson {firstUse with product := row1Transfer}) == some .invalidDeclaration
#guard changeBoth r#""forcing_error":"1/20""# r#""forcing_error":"-1/20""# == some .invalidDeclaration
#guard changeBoth r#""window":{"lower":"0/1","upper":"19/20"}"# r#""window":{"lower":"1/1","upper":"19/20"}"# ==
  some .invalidDeclaration
#guard changeBoth (r#""uses":["# ++ originalJson earlyEvent ++ "," ++ originalJson earlyEvent ++ "," ++ originalJson lateEvent)
  (r#""uses":["# ++ originalJson earlyEvent ++ "," ++ originalJson lateEvent) == some .invalidDeclaration
#guard changeBoth r#""maximum_risk":"3/10""# r#""maximum_risk":"1/4""# == some .invalidDeclaration
#guard changeBoth r#"{"kind":"at_most","upper":"129/160"}"# r#"{"kind":"at_least","lower":"129/160"}"# ==
  some .projectionsMismatch

#guard refusal sharedRequest (sharedReport.replace (originalJson studyOriginal) (originalJson conflictStudy)) ==
  some .scopeMismatch
#guard refusal sharedRequest (sharedReport.replace (originalJson sharedChronology) (originalJson row1Dating)) ==
  some .scopeMismatch
#guard refusal sharedRequest (sharedReport.replace (originalJson sharedCalibration) (originalJson sharedForcing)) ==
  some .scopeMismatch
#guard refusal sharedRequest (sharedReport.replace (originalJson sharedForcing) (originalJson sharedAncestry)) ==
  some .scopeMismatch
#guard refusal sharedRequest (sharedReport.replace (originalJson sharedAncestry) (originalJson originAArchive)) ==
  some .scopeMismatch
#guard refusal sharedRequest (sharedReport.replace (originalJson row1Observation) (originalJson row2Observation)) ==
  some .scopeMismatch
#guard refusal sharedRequest conflictReport == some .scopeMismatch
#guard refusal sharedRequest (sharedReport.replace ("," ++ expectedThirdResult) "") == some .projectionsMismatch
#guard refusal sharedRequest (sharedReport.replace r#""upper":"149/160""# r#""upper":"161/160""#) ==
  some .projectionsMismatch
#guard refusal sharedRequest (sharedReport.replace r#""informative_units":1"# r#""informative_units":2"#) ==
  some .unitsMismatch
#guard refusal sharedRequest (sharedReport.replace r#""enrolled_units":2"# r#""enrolled_units":3"#) ==
  some .unitsMismatch
#guard refusal sharedRequest (sharedReport.replace r#""conditional_risk_upper":"3/10""# r#""conditional_risk_upper":"1/20""#) ==
  some .riskMismatch
#guard refusal conflictRequest (conflictReport.replace r#""issued":null"# (r#""issued":"# ++ originalJson reuseAttempt)) ==
  some .issuanceMismatch
#guard refusal sharedRequest (sharedReport.replace r#""conditional_risk_upper":"#
  r#""actual_study_sampling":true,"conditional_risk_upper":"#) == some .reportRejected
#guard refusal sharedRequest (sharedReport.replace r#""enrolled_units":"#
  r#""proven_fixed_target_membership":true,"enrolled_units":"#) == some .reportRejected
#guard refusal sharedReport sharedReport == some .requestRejected

#print axioms original_adaptive_projection_risk
#print axioms originals_share_age_but_have_distinct_information
#print axioms conflict_retains_empty_result
#print axioms original_late_draw_misses_the_selected_projection

end GeoLean.JointProxyStudyFixture
