import GeoLean.Statistics.StatisticalProgramReplay
import GeoLean.Statistics.UniformUnit

namespace GeoLean.StatisticalProgramFixture

open GeoLean.General (SourceIndex)
open GeoLean.Statistics GeoLean.Statistics.StatisticalProgram
open GeoLean.Statistics.StatisticalProgramReplay
open GeoLean.Statistics.JointProxyInference (Band)
open GeoLean.Wire
open MeasureTheory Set
open scoped unitInterval

set_option maxRecDepth 40000
set_option maxHeartbeats 18000000

private def limits : Limits := {bytes := 12288}
private def raw (text : String) := text.toUTF8.data.toList

private def fixedRequestText := include_str "../../fixtures/statistical_program/fixed-request.json"
private def fixedTraceText := include_str "../../fixtures/statistical_program/fixed-trace.json"
private def fixedReportText := include_str "../../fixtures/statistical_program/fixed-report.json"
private def stoppedRequestText := include_str "../../fixtures/statistical_program/stopped-request.json"
private def stoppedTraceText := include_str "../../fixtures/statistical_program/stopped-trace.json"
private def stoppedReportText := include_str "../../fixtures/statistical_program/stopped-report.json"

private def candidateOriginal : SourceIndex :=
  ⟨"sha256:4301ff1c4338f0b5299ab4ed53094c546fca8b6e4d14f8203dfcc019cb65c421", 87⟩
private def estimandOriginal : SourceIndex :=
  ⟨"sha256:f0b1ed349efcbcbf450b5480fb5deac612dcae008d90cc42b3d91d6996a0bece", 82⟩
private def methodOriginal : SourceIndex :=
  ⟨"sha256:8a0fd52020798d7e5084afe07dea0ec64594aec6c243bf2ccc5490ef449c43ff", 71⟩
private def jointOriginal : SourceIndex :=
  ⟨"sha256:1f4f4f52407a9298ea12442c5f205b186241427d886dcc88acf25c24f0fa5859", 202⟩
private def fitting : SourceIndex :=
  ⟨"sha256:48a27a6719e35bac36a06f2fe30505d944efd2f7c359e23f6a9ada1e588d1467", 58⟩
private def calibration : SourceIndex :=
  ⟨"sha256:b4eae5dd224687774fad081d3e91e5ff892e50239769acb31c171399c01b899e", 62⟩
private def heldOut : SourceIndex :=
  ⟨"sha256:789a522d270615a5d889c46f24f4c0468c05279e6dd01d563c1d5e515d75acaa", 59⟩
private def streamOrigin : SourceIndex :=
  ⟨"sha256:09f14b6002fa6ad5ce041d0a46fd2be27325872bc8273554ab27c46fa02ec037", 77⟩
private def generatorOriginal : SourceIndex :=
  ⟨"sha256:2603d42b08a2878474b626364f50f60c65ff76f8d607c8075627592b126881a6", 76⟩
private def initialState : SourceIndex :=
  ⟨"sha256:a7c3e7f660d5066fb4bd322ee5d0ef6f39c6b0e5aef91bb3a9e6e814abb29190", 52⟩
private def afterState : SourceIndex :=
  ⟨"sha256:20b38a16309a40a1de9ee1e01b00ed3bdc95bd27a17f0e84e0c3ff2c944dc595", 63⟩
private def drawOriginal : SourceIndex :=
  ⟨"sha256:e9c948f287b91ba2b5c38e5ac06bff670baf8bc7f454662e4bc3f095f61d0703", 190⟩
private def streamA : SourceIndex :=
  ⟨"sha256:f5b2f6d68f15b541cf4b0826bc354f6518b13c1a5cd827ad3cb3d644418afa13", 378⟩
private def streamB : SourceIndex :=
  ⟨"sha256:bb05b3e506f8c175bbd3569b8b309aad73d90a597d992a691ddeacac48fb68b3", 378⟩
private def slotOne : SourceIndex :=
  ⟨"sha256:88d9fdb93c6a67c12052065f82740840d28d9273be76ba83f13c57189455d7dd", 351⟩
private def slotTwo : SourceIndex :=
  ⟨"sha256:e6ba27a288fbeaf50e10a1ce9401ab63f0ab21730fb899b069a3e895c6e37458", 351⟩
private def slotThree : SourceIndex :=
  ⟨"sha256:49b21e7cbc2e2619af4c6fe07f939e6743ac8bb48e6157026b07962563cc638c", 351⟩
private def captureOne : SourceIndex :=
  ⟨"sha256:a445c5b02e29231a8c853044822dbd10c1b4904e55a66c7d8e3acda08022747f", 408⟩
private def captureTwo : SourceIndex :=
  ⟨"sha256:2475e835c283607fbcd6df37906ca11913be091392fd3ebab849256ce003f452", 225⟩
private def captureThree : SourceIndex :=
  ⟨"sha256:41e3d3c8a760349e9cc4c2515975efbca0564092329eebd81dafaf3389d96e22", 408⟩
private def fixedRule : SourceIndex :=
  ⟨"sha256:715dbe2076c4f30e184d947bc684d820b8decfce906785ad9f038aa470a77cb5", 55⟩
private def filtrationOriginal : SourceIndex :=
  ⟨"sha256:a4ab956b6cd7d71a3f3d84734ef5fda1057c9480c43d3fdac03a360d309c1f6c", 93⟩
private def registeredRule : SourceIndex :=
  ⟨"sha256:852417e035dff1b2e8d5774be13b01b8e301bf0fa1bc03b10072fd1c8a2539a0", 187⟩
private def timingWarrant : SourceIndex :=
  ⟨"sha256:c8902e9bc89da89772300906387e179daa022fe37256097592bd6f6092cb12d3", 273⟩
private def fixedProgram : SourceIndex :=
  ⟨"sha256:74f60df978fdc6c44a32cfeefba4276956e4e891611344e55da342805fbe8e52", 616⟩
private def stoppedProgram : SourceIndex :=
  ⟨"sha256:b728663675ff6d318498a3be8133eb79d4e627cf75b88cde8b9f20025230c57c", 855⟩
private def fixedTraceOriginal : SourceIndex :=
  ⟨"sha256:342e39a1a86e68d2232e9fd969c23b815dabcf1806dce228f38ed5c979f3e042", 4271⟩
private def stoppedTraceOriginal : SourceIndex :=
  ⟨"sha256:39ab43362091d83f57eb7f9d233f445367622793576dd928afa47ff4e8b414dd", 3992⟩
private def lawOriginal : SourceIndex :=
  ⟨"sha256:5edfb3b543eafb684fc55d71be982e99ee5b3f728f04442dbc46a5483912f89a", 64⟩
private def leftOriginal : SourceIndex :=
  ⟨"sha256:c5a56709ea5f78d2f28c6f918a18ae537e06f0ae0b1b425c200556de8621608f", 37⟩
private def rightOriginal : SourceIndex :=
  ⟨"sha256:dd5bf19ac6413d994e9683cfe11e4f323439de9cb93c98c113e4ca1816300e7b", 37⟩
private def leftWarrant : SourceIndex :=
  ⟨"sha256:328379500b82c0d46a0a3225db3566667c1d4a63789c06618c9ee62ba9216566", 67⟩
private def rightWarrant : SourceIndex :=
  ⟨"sha256:528e313c9a0730c67f23685d3c7297d90bea4dbd32559b8deaef5ed063c8bb7f", 72⟩

private def fallback : Band := ⟨0, 1⟩
private def firstSlot : Slot := ⟨slotOne, streamA, 0, heldOut, 1 / 4, fallback⟩
private def secondSlot : Slot := ⟨slotTwo, streamB, 0, heldOut, 1 / 2, fallback⟩
private def thirdSlot : Slot := ⟨slotThree, streamA, 0, heldOut, 1 / 4, fallback⟩

private def scope (program : SourceIndex) (kind : TargetKind) : Scope :=
  ⟨program, candidateOriginal, lawOriginal, estimandOriginal, methodOriginal, kind,
    .difference ⟨0, 0, 0, 0, 0, 0, 0⟩⟩

private def declaration (originals : Scope) (stopping : Stopping) : Declaration :=
  ⟨originals, ⟨[fitting], [calibration], [heldOut]⟩, .joint jointOriginal, stopping, 1,
    [⟨streamA, streamOrigin, generatorOriginal, initialState⟩,
      ⟨streamB, streamOrigin, generatorOriginal, initialState⟩],
    [firstSlot, secondSlot, thirdSlot]⟩

private def fixedDeclaration := declaration (scope fixedProgram .ensembleMean) (.fixed fixedRule)
private def stoppedDeclaration := declaration (scope stoppedProgram .sequentialEvaluation)
  (.registered filtrationOriginal registeredRule timingWarrant)

private def firstRow : Row :=
  ⟨firstSlot, streamOrigin, generatorOriginal,
    .completed ⟨captureOne, 10, 11, initialState, some afterState, some drawOriginal⟩ ⟨1 / 20, 19 / 20⟩⟩

private def failedRow : Row :=
  ⟨secondSlot, streamOrigin, generatorOriginal,
    .failed ⟨captureTwo, 12, 13, initialState, none, none⟩ .numerical⟩

private def lastFixedRow : Row :=
  ⟨thirdSlot, streamOrigin, generatorOriginal,
    .completed ⟨captureThree, 14, 15, initialState, some afterState, some drawOriginal⟩ ⟨0, 9 / 10⟩⟩

private def lastPendingRow : Row := ⟨thirdSlot, streamOrigin, generatorOriginal, .pending⟩

private def fixedTrace : Trace :=
  ⟨fixedDeclaration.originals, fixedDeclaration.stopping, 3, 20, some slotOne,
    [firstRow, failedRow, lastFixedRow]⟩

private def stoppedTrace : Trace :=
  ⟨stoppedDeclaration.originals, stoppedDeclaration.stopping, 2, 14, some slotOne,
    [firstRow, failedRow, lastPendingRow]⟩

private def leftMarginal : DependentRiskSource.Marginal := ⟨leftOriginal, leftWarrant, 1 / 20⟩
private def rightMarginal : DependentRiskSource.Marginal := ⟨rightOriginal, rightWarrant, 1 / 10⟩
private def risk : DependentRiskSource.Declaration :=
  ⟨lawOriginal, [leftOriginal, leftOriginal, rightOriginal], [leftMarginal, rightMarginal], 3 / 20⟩

private def fixedRequest : Request := ⟨fixedDeclaration, fixedTraceOriginal, risk⟩
private def stoppedRequest : Request := ⟨stoppedDeclaration, stoppedTraceOriginal, risk⟩
private def fixedReport : Report := ⟨fixedTraceOriginal, ⟨1 / 80, 77 / 80⟩, 3, 3 / 20⟩
private def stoppedReport : Report := ⟨stoppedTraceOriginal, ⟨1 / 80, 79 / 80⟩, 3, 3 / 20⟩

private def fixedCertificate :
    OriginalCertificate (raw fixedRequestText) (raw fixedTraceText) (raw fixedReportText) limits where
  requested := fixedRequest
  trace := fixedTrace
  report := fixedReport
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

private def stoppedCertificate :
    OriginalCertificate (raw stoppedRequestText) (raw stoppedTraceText) (raw stoppedReportText) limits where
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

#guard (replay (raw fixedRequestText) (raw fixedTraceText) (raw fixedReportText) limits).toOption.map
  (fun proof => proof.report) == some fixedReport

#guard (replay (raw stoppedRequestText) (raw stoppedTraceText) (raw stoppedReportText) limits).toOption.map
  (fun proof => proof.report) == some stoppedReport

private def leftTail : Set I := {u | (u : ℝ) ≤ 1 / 20}
private def rightTail : Set I := {u | (u : ℝ) ≤ 9 / 10}ᶜ

private theorem leftMeasured : MeasurableSet leftTail :=
  measurableSet_le measurable_subtype_coe measurable_const

private theorem rightMeasured : MeasurableSet rightTail :=
  (measurableSet_le measurable_subtype_coe measurable_const).compl

private theorem leftMass : UniformUnit.law.real leftTail = 1 / 20 :=
  UniformUnit.threshold_mass _ (by norm_num) (by norm_num)

private theorem rightMass : UniformUnit.law.real rightTail = 1 / 10 := by
  let lower : Set I := {u | (u : ℝ) ≤ 9 / 10}
  have measured : MeasurableSet lower := measurableSet_le measurable_subtype_coe measurable_const
  have mass : UniformUnit.law.real lower = 9 / 10 :=
    UniformUnit.threshold_mass _ (by norm_num) (by norm_num)
  have partition := measureReal_add_measureReal_compl (μ := UniformUnit.law) measured
  rw [measureReal_univ_eq_one, mass] at partition
  change UniformUnit.law.real lowerᶜ = _
  linarith

private theorem distinctTails : rightOriginal ≠ leftOriginal := by decide

private def resolve (source : SourceIndex) : Set I :=
  if source = leftOriginal then leftTail else if source = rightOriginal then rightTail else ∅

private noncomputable def jointRisk : DependentRiskSource.Interpretation (Ω := I) risk where
  lawOriginal := lawOriginal
  exact_law := rfl
  law := UniformUnit.law
  probability := inferInstance
  event := resolve
  measurable_events := by
    intro reference _
    unfold resolve
    split_ifs
    · exact leftMeasured
    · exact rightMeasured
    · exact MeasurableSet.empty
  marginals := by
    intro entry relevant
    change entry ∈ [leftMarginal, rightMarginal] at relevant
    simp only [List.mem_cons, List.not_mem_nil, or_false] at relevant
    rcases relevant with rfl | rfl
    · exact ⟨by norm_num [leftMarginal, resolve, leftMass]⟩
    · exact ⟨by norm_num [rightMarginal, resolve, distinctTails, rightMass]⟩

private theorem safeWindow (world : I) (safe : world ∉ DependentRiskSource.eventUnion resolve risk.uses) :
    1 / 20 < (world : ℝ) ∧ (world : ℝ) ≤ 9 / 10 := by
  constructor
  · apply lt_of_not_ge
    intro early
    exact safe ⟨leftOriginal, by simp [risk], by simpa [resolve, leftTail] using early⟩
  · by_contra! late
    exact safe ⟨rightOriginal, by simp [risk], by simpa [resolve, rightTail, distinctTails] using late⟩

private def information : Filtration ℕ (inferInstance : MeasurableSpace I) where
  seq n := if n = 0 then ⊥ else inferInstance
  mono' := by
    intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · have hb : b ≠ 0 := by omega
      simp [ha, hb]
  le' := by
    intro n
    split_ifs <;> simp

private def earlyStop : Set I := {u | (u : ℝ) ≤ 1 / 2}

private noncomputable def stop : I → ℕ := by
  classical
  exact earlyStop.piecewise (fun _ => 2) (fun _ => 3)

private theorem stopLawful : IsStoppingTime information stop := by
  classical
  have observed : MeasurableSet[information 1] earlyStop := by
    change MeasurableSet earlyStop
    exact measurableSet_le measurable_subtype_coe measurable_const
  exact (isStoppingTime_const information 2).piecewise_of_le
    (isStoppingTime_const information 3) (fun _ => by decide) (fun _ => by decide) observed

private noncomputable def observedWorld : I := ⟨1 / 4, ⟨by norm_num, by norm_num⟩⟩

private theorem stopObserved : stop observedWorld = 2 := by
  have member : observedWorld ∈ earlyStop := by norm_num [earlyStop, observedWorld]
  simp [stop, member]

private theorem rowsEnclose (last : Row)
    (lastCovers : ∀ world : I, (world : ℝ) ≤ 9 / 10 → last.band.Contains (world : ℝ))
    (row : Row) (retained : row ∈ [firstRow, failedRow, last]) (world : I)
    (safe : world ∉ DependentRiskSource.eventUnion resolve risk.uses) :
    row.band.Contains (world : ℝ) := by
  have ⟨lower, upper⟩ := safeWindow world safe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at retained
  rcases retained with rfl | rfl | rfl
  · norm_num [Band.Contains, Row.band, firstRow]
    exact ⟨lower.le, by linarith⟩
  · norm_num only [Band.Contains, Row.band, failedRow, secondSlot, fallback, Rat.cast_zero, Rat.cast_one]
    exact ⟨world.property.1, world.property.2⟩
  · exact lastCovers world upper

private theorem fixedLastCovers (world : I) (upper : (world : ℝ) ≤ 9 / 10) :
    lastFixedRow.band.Contains (world : ℝ) := by
  simpa [Band.Contains, Row.band, lastFixedRow] using And.intro world.property.1 upper

private theorem pendingLastCovers (world : I) (_upper : (world : ℝ) ≤ 9 / 10) :
    lastPendingRow.band.Contains (world : ℝ) := by
  norm_num only [Band.Contains, Row.band, lastPendingRow, thirdSlot, fallback, Rat.cast_zero, Rat.cast_one]
  exact ⟨world.property.1, world.property.2⟩

private noncomputable def meaning (selected : Declaration) (trace : Trace) (last : Row)
    (ordered : trace.rows = [firstRow, failedRow, last])
    (lastWeight : last.slot.weight = 1 / 4)
    (exactLaw : risk.law = selected.originals.law)
    (dependence : selected.dependence = .joint jointOriginal)
    (stopping : StoppingEvidence (Ω := I) trace.stopping trace.attempted)
    (lastCovers : ∀ world : I, (world : ℝ) ≤ 9 / 10 → last.band.Contains (world : ℝ)) :
    Interpretation I selected trace risk where
  originals := selected.originals
  exact_scope := rfl
  exact_law := exactLaw
  jointRisk := jointRisk
  draw := fun _ _ world => (world : ℝ)
  measurable_draw := fun _ _ => measurable_subtype_coe
  independent := by
    intro original impossible
    rw [dependence] at impossible
    cases impossible
  stopping := stopping
  transform := fun _ value => ⟨value⟩
  estimand := fun world => ⟨(world : ℝ)⟩
  registered_estimand := by
    intro world _
    simp [Trace.weightedValue, ordered, firstRow, firstSlot, failedRow, secondSlot, lastWeight]
    ring
  enclosure := by
    intro row retained world safe
    rw [ordered] at retained
    exact rowsEnclose last lastCovers row retained world safe

private noncomputable def fixedMeaning : Interpretation I fixedDeclaration fixedTrace risk :=
  meaning fixedDeclaration fixedTrace lastFixedRow rfl rfl rfl rfl
    (.fixed fixedRule 3) fixedLastCovers

private noncomputable def stoppedMeaning : Interpretation I stoppedDeclaration stoppedTrace risk :=
  meaning stoppedDeclaration stoppedTrace lastPendingRow rfl rfl rfl rfl
    (.registered filtrationOriginal registeredRule timingWarrant 2 information stop observedWorld
      stopLawful stopObserved) pendingLastCovers

theorem fixed_original_weighted_risk :
    Risk.Bound UniformUnit.law {u : I | ¬ (⟨1 / 80, 77 / 80⟩ : Band).Contains (u : ℝ)} (3 / 20) := by
  have bound := fixedCertificate.conditional_failure fixedMeaning
  change Risk.Bound UniformUnit.law {u : I | ¬ fixedReport.band.Contains (u : ℝ)}
    (((3 / 20 : ℚ)) : ℝ) at bound
  simpa [fixedReport] using bound

theorem stopped_original_weighted_risk :
    Risk.Bound UniformUnit.law {u : I | ¬ (⟨1 / 80, 79 / 80⟩ : Band).Contains (u : ℝ)} (3 / 20) := by
  have bound := stoppedCertificate.conditional_failure stoppedMeaning
  change Risk.Bound UniformUnit.law {u : I | ¬ stoppedReport.band.Contains (u : ℝ)}
    (((3 / 20 : ℚ)) : ℝ) at bound
  simpa [stoppedReport] using bound

theorem named_aliases_share_draw_and_failed_or_pending_slots_keep_weight (world : I) :
    fixedMeaning.draw firstRow.streamOrigin firstRow.slot.drawOrdinal world =
      fixedMeaning.draw failedRow.streamOrigin failedRow.slot.drawOrdinal world ∧
    failedRow.band = fallback ∧ lastPendingRow.band = fallback ∧
    fixedTrace.weightedBand = ⟨1 / 80, 77 / 80⟩ ∧ stoppedTrace.weightedBand = ⟨1 / 80, 79 / 80⟩ := by
  exact ⟨fixedMeaning.shared_draw_value rfl rfl world, rfl, rfl,
    fixedCertificate.band_exact.symm, stoppedCertificate.band_exact.symm⟩

theorem lawful_stop_can_also_take_the_later_branch :
    IsStoppingTime information stop ∧ stop observedWorld = 2 ∧ stop (1 : I) = 3 := by
  have outside : (1 : I) ∉ earlyStop := by norm_num [earlyStop]
  exact ⟨stopLawful, stopObserved, by simp [stop, outside]⟩

private def refusal (request trace report : String) : Option Failure :=
  match replay (raw request) (raw trace) (raw report) limits with
  | .error failure => some failure
  | .ok _ => none

private def pin (source : SourceIndex) : String :=
  r#"{"bytes":"# ++ toString source.bytes ++ r#","sha256":""# ++ source.digest ++ "\"}"

private def withLength (traceOriginal : SourceIndex) (trace : String) (document : String) : String :=
  document.replace (pin traceOriginal) (pin { traceOriginal with bytes := trace.toUTF8.size })

private def fixedChanged (request trace : String) : Option Failure :=
  refusal (withLength fixedTraceOriginal trace request) trace (withLength fixedTraceOriginal trace fixedReportText)

private def fixedChange (trace : String) : Option Failure := fixedChanged fixedRequestText trace

private def stoppedChange (trace : String) : Option Failure :=
  refusal (withLength stoppedTraceOriginal trace stoppedRequestText) trace
    (withLength stoppedTraceOriginal trace stoppedReportText)

private def snapshotField (field : String) (source : SourceIndex) : String :=
  "\"" ++ field ++ "\":" ++ pin source

#guard refusal (fixedRequestText.replace "geolean-statistical-program-request/1"
  "geolean-statistical-program-request/9") fixedTraceText fixedReportText == some .requestRejected
#guard refusal (fixedRequestText.replace "\"frozen_at\":1" "\"frozen_at\":1,\"frozen_at\":0")
  fixedTraceText fixedReportText == some .requestRejected
#guard refusal fixedRequestText (fixedTraceText ++ " ") fixedReportText == some .traceSizeMismatch
#guard fixedChange (fixedTraceText.replace "geolean-statistical-program-trace/1"
  "geolean-statistical-program-trace/9") == some .traceRejected
#guard refusal fixedRequestText fixedTraceText (fixedReportText.replace
  (pin fixedTraceOriginal) (pin stoppedTraceOriginal)) == some .traceReferenceMismatch

private def rowSeparator := "},{\"generator\":"

private def omittedFailure : String :=
  match fixedTraceText.splitOn rowSeparator with
  | [before, _, after] => before ++ rowSeparator ++ after
  | _ => ""

#guard fixedChange omittedFailure == some .invalidTrace
#guard fixedChange (fixedTraceText.replace "\"weight\":\"1/2\"" "\"weight\":\"0/1\"")
  == some .invalidTrace
#guard fixedChanged (fixedRequestText.replace "\"weight\":\"1/2\"" "\"weight\":\"0/1\"")
  (fixedTraceText.replace "\"weight\":\"1/2\"" "\"weight\":\"0/1\"") == some .invalidDeclaration
#guard fixedChanged (fixedRequestText.replace (pin slotThree) (pin slotOne))
  (fixedTraceText.replace (pin slotThree) (pin slotOne)) == some .invalidDeclaration
#guard fixedChanged (fixedRequestText.replace (pin heldOut) (pin fitting))
  (fixedTraceText.replace (pin heldOut) (pin fitting)) == some .invalidDeclaration
#guard fixedChange (fixedTraceText.replace (snapshotField "candidate" candidateOriginal)
  (snapshotField "candidate" jointOriginal)) == some .invalidTrace

#guard fixedChanged (fixedRequestText.replace "\"kind\":\"joint\"" "\"kind\":\"independent\"")
  fixedTraceText == some .invalidDeclaration

private def aliasedStreamPrefix (generator state : SourceIndex) : String :=
  snapshotField "generator" generator ++ "," ++ snapshotField "initial_state" state ++ "," ++
    snapshotField "origin" streamOrigin ++ "," ++ snapshotField "original" streamB

#guard fixedChanged (fixedRequestText.replace (aliasedStreamPrefix generatorOriginal initialState)
  (aliasedStreamPrefix methodOriginal initialState)) fixedTraceText == some .invalidDeclaration
#guard fixedChanged (fixedRequestText.replace (aliasedStreamPrefix generatorOriginal initialState)
  (aliasedStreamPrefix generatorOriginal afterState)) fixedTraceText == some .invalidDeclaration

#guard fixedChange (fixedTraceText.replace (snapshotField "before_state" initialState)
  (snapshotField "before_state" afterState)) == some .invalidTrace

private def secondSlotPrefix (ordinal : ℕ) : String :=
  "\"draw_ordinal\":" ++ toString ordinal ++ ",\"fallback\":{\"lower\":\"0/1\",\"upper\":\"1/1\"}," ++
    snapshotField "input" heldOut ++ "," ++ snapshotField "original" slotTwo

#guard fixedChanged (fixedRequestText.replace (secondSlotPrefix 0) (secondSlotPrefix 1))
  (fixedTraceText.replace (secondSlotPrefix 0) (secondSlotPrefix 1)) == some .invalidTrace

private def completionPrefix (capture draw : SourceIndex) : String :=
  snapshotField "draw" draw ++ ",\"opened_at\":14," ++ snapshotField "original" capture

#guard fixedChange (fixedTraceText.replace (completionPrefix captureThree drawOriginal)
  (completionPrefix captureThree captureOne)) == some .invalidTrace
#guard fixedChange (fixedTraceText.replace (snapshotField "issued_slot" slotOne)
  (snapshotField "issued_slot" slotTwo)) == some .invalidTrace
#guard stoppedChange (stoppedTraceText.replace (snapshotField "issued_slot" slotOne)
  (snapshotField "issued_slot" slotThree)) == some .invalidTrace
#guard fixedChanged (fixedRequestText.replace "\"frozen_at\":1" "\"frozen_at\":10")
  fixedTraceText == some .invalidTrace
#guard fixedChange (fixedTraceText.replace "\"decision_at\":20" "\"decision_at\":14")
  == some .invalidTrace
#guard fixedChange (fixedTraceText.replace (snapshotField "original" fixedRule)
  (snapshotField "original" timingWarrant)) == some .invalidTrace
#guard fixedChange (fixedTraceText.replace "\"attempted\":3" "\"attempted\":2")
  == some .invalidTrace
#guard stoppedChange (stoppedTraceText.replace "\"attempted\":2" "\"attempted\":1")
  == some .invalidTrace
#guard stoppedChange (stoppedTraceText.replace "\"attempted\":2" "\"attempted\":3")
  == some .invalidTrace

#guard fixedChanged (fixedRequestText.replace "\"maximum_risk\":\"3/20\"" "\"maximum_risk\":\"1/20\"")
  fixedTraceText == some .invalidRisk
#guard fixedChanged (fixedRequestText.replace ("\"risk\":{" ++ snapshotField "law" lawOriginal)
  ("\"risk\":{" ++ snapshotField "law" generatorOriginal)) fixedTraceText == some .invalidRisk
#guard refusal fixedRequestText fixedTraceText (fixedReportText.replace "\"retained\":3" "\"retained\":2")
  == some .summaryMismatch
#guard refusal fixedRequestText fixedTraceText (fixedReportText.replace "\"upper\":\"77/80\"" "\"upper\":\"79/80\"")
  == some .summaryMismatch
#guard refusal fixedRequestText fixedTraceText
  (fixedReportText.replace "\"conditional_risk_upper\":\"3/20\"" "\"conditional_risk_upper\":\"1/20\"")
  == some .summaryMismatch
#guard refusal fixedRequestText fixedTraceText
  (fixedReportText.replace "\"retained\":3" "\"retained\":3,\"observed_membership\":true") == some .reportRejected

theorem admitted_reports_allow_real_misses : ¬ fixedReport.band.Contains ((1 : I) : ℝ) ∧
    ¬ stoppedReport.band.Contains ((1 : I) : ℝ) := by
  norm_num [fixedReport, stoppedReport, Band.Contains]

#print axioms fixed_original_weighted_risk
#print axioms stopped_original_weighted_risk
#print axioms named_aliases_share_draw_and_failed_or_pending_slots_keep_weight
#print axioms lawful_stop_can_also_take_the_later_branch
#print axioms admitted_reports_allow_real_misses

end GeoLean.StatisticalProgramFixture
