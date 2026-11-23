import GeoLeanExamples.StatisticalProgramTraces
import GeoLean.Statistics.StatisticalProgramReplay
import GeoLean.Statistics.UniformUnit

namespace GeoLean.StatisticalProgramFixture

open GeoLean.General (SourceIndex)
open GeoLeanExamples.StatisticalProgramTraces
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
