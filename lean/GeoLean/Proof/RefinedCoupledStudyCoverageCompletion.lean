import GeoLean.Proof.RefinedCoupledStudyCoverage

/-! Close the statistical part using the witnessed outcomes from the same
prospectively checked full-gain procedure. -/
namespace GeoLean.Proof.RefinedCoupledStudyCoverage

open GeoLean.Wire GeoLean.Dynamics GeoLean.Statistics
open GeoLean.Dynamics.E2ECoupledForwardTerminals
open GeoLean.Dynamics.ForcedMultirateHistory (OriginalHistory RealPoint decodeOriginalHistory)
open GeoLean.Dynamics.FEMForcingTransfer (QoI)
open GeoLean.Dynamics.ForcedSharedAgeSupport.FittedReadouts
open GeoLean.Dynamics.SharedAgeInverseInputs (OriginalRequest Custody Witnesses)
open GeoLean.Proof.CoupledStudyCoverage (Endpoint Prepared FittedCoverageFor)
open GeoLean.Statistics.SharedHistoryCoverage
open GeoLean.Statistics.SharedStudyCoverage (Anchors Matches)

variable {limits : Limits} {bits resultBits : ℕ} {pins : Custody} {raw : OriginalRequest}
variable {witnesses : Witnesses} {statistical : StatisticalOriginals}
variable {witness : GeoLean.RecordedRun.ConfirmationWords.Pins} {anchors : Anchors}
variable {study : Prepared limits bits resultBits pins raw witnesses statistical.execution anchors}
variable {refined : Refinement study} {selected : Selection} {identification : List UInt8}
variable {forwardPins : E2EForwardPublication.Custody} {forwardRaw : PublicationOriginals}

structure Checked
    (ready : Ready refined selected statistical.procedure identification forwardPins forwardRaw)
    (witness : GeoLean.RecordedRun.ConfirmationWords.Pins) where
  result : StatisticalReplay
  evidence : StatisticalEvidence witness statistical limits result

/-- The two stages share the exact execution and procedure bytes. The caller
selects and authenticates the witness originals before this replay. -/
def replayReady
    (ready : Ready refined selected statistical.procedure identification forwardPins forwardRaw)
    (witness : GeoLean.RecordedRun.ConfirmationWords.Pins) :
    Except StatisticsRefusal (Checked ready witness) := do
  match accepted : replayWitnessedStatistics witness statistical limits with
  | .ok result => return ⟨result, replayWitnessedStatistics_sound accepted⟩
  | .error reason => throw reason

theorem Checked.fitted_exact
    {ready : Ready refined selected statistical.procedure identification forwardPins forwardRaw}
    (checked : Checked ready witness) : checked.result.fitted = ready.fitted := by
  obtain ⟨_, procedure, _, _, procedureRead, fittedRead, _⟩ := checked.evidence.sources
  have same := Option.some.inj (procedureRead.symm.trans ready.procedureRead)
  exact Option.some.inj ((same ▸ fittedRead).symm.trans ready.fittedRead)

theorem Checked.design_sound
    {ready : Ready refined selected statistical.procedure identification forwardPins forwardRaw}
    (checked : Checked ready witness) :
    Matches checked.result.fitted (reference refined ready.parent.model) study.inverse.result.projection.posterior ∧
    checked.result.fitted.design.Valid ∧ FrozenBounds checked.result.fitted.design := by
  rw [checked.fitted_exact]
  exact ready.design_sound

private theorem refinedEndpoint {protocol : Value} {base : OriginalHistory}
    {lower upper time name reg alignment packet bits resultBits document}
    {row : ProjectedHistory protocol base.history reg lower upper time name}
    (endpoint : Endpoint (base := base) row alignment packet bits resultBits document)
    (original : QoI packet lower upper) {lo hi : ℚ} (refinement : QoI packet lo hi)
    {candidate : OriginalHistory} {solution : ℝ → RealPoint}
    (decoded : decodeOriginalHistory bits resultBits document = some candidate)
    (trace : TrajectoryAt reg base candidate (FEMReservoirSampling.physicalOutput packet) solution) :
    let box := row.refinedBounds lo hi
    (⟨box.slow.1, box.slow.2⟩ : Band).Contains (solution (time : ℝ)).1 ∧
    (⟨box.fast.1, box.fast.2⟩ : Band).Contains (solution (time : ℝ)).2 := by
  have same := Option.some.inj (decoded.symm.trans endpoint.decoded)
  subst candidate
  exact row.refinedEncloses endpoint.sameLaw endpoint.replayed endpoint.horizon endpoint.forcing original refinement trace

/-- All four intervals have the registered simultaneous lower coverage under
the formal word law, on the same pair of trajectories and fitted posterior. -/
theorem Checked.coverage
    {ready : Ready refined selected statistical.procedure identification forwardPins forwardRaw}
    (checked : Checked ready witness)
    (retain : Words checked.result.fitted.design → Fin checked.result.fitted.design.params.count → Bool) :
    checked.result.published = expectedStatistics checked.result.fitted.design checked.result.counts ∧
    (19/20 : ℚ) ≤ checked.result.published.coverage ∧
    ∃ prior, let ctx := study.inverse.inputs.context
      likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧
      FittedCoverageFor study checked.result (reference refined ready.parent.model) prior retain := by
  let projection := study.forward.projection
  let fem := (SharedAgeInverseInputs.replay_sources study.accepted).fem.enclosures.continuumOutput
  exact study.coverage_of_endpoints checked.evidence
    (reference refined ready.parent.model) checked.design_sound.1
    (projection.first.refinedBounds refined.lower refined.upper)
    (projection.second.refinedBounds refined.lower refined.upper) rfl
    (refinedEndpoint study.first fem refined.samePacket)
    (refinedEndpoint study.second fem refined.samePacket) retain

#print axioms Checked.design_sound
#print axioms Checked.coverage

end GeoLean.Proof.RefinedCoupledStudyCoverage
