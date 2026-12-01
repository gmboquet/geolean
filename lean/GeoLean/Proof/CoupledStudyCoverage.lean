import GeoLean.Proof.ControlledStudyCoverage
import GeoLean.Statistics.CoupledForwardCoverage

/-! Coverage of the fitted trajectories on the same registered coupled law
that supplies the prospective forward terminal rows. -/
namespace GeoLean.Proof.CoupledStudyCoverage

open GeoLean.Wire GeoLean.Dynamics GeoLean.Statistics MeasureTheory
open GeoLean.Dynamics.E2ECoupledForwardTerminals
open GeoLean.Dynamics.ForcedMultirateHistory (OriginalHistory RealPoint Result decodeOriginalHistory)
open GeoLean.Dynamics.FEMForcingTransfer (QoI TransferConditions)
open GeoLean.Dynamics.ForcedSharedAgeSupport (candidateRegistration checkCandidateInput)
open GeoLean.Dynamics.ForcedSharedAgeSupport.FittedReadouts
open GeoLean.Dynamics.SharedAgeInverseInputs (Custody OriginalRequest Witnesses)
open GeoLean.Statistics.SharedStudyCoverage (Anchors fittedTerminals fittedWeights)
open GeoLean.Statistics.SharedHistoryCoverage
open GeoLean.Proof.ControlledStudyCoverage (posteriorWeight posteriorWeight_in_row SimultaneousAt)

inductive EndpointRefusal where
  | original
  | candidateLaw
  | enclosure
  | horizon
  | forcing
  deriving DecidableEq, Repr

structure Endpoint {protocol : Value} {base : OriginalHistory} {lower upper time : ℚ} {name : String}
    {reg : FEMForcingTransfer.Registration}
    (_ : ProjectedHistory protocol base.history reg lower upper time name)
    (alignment : Value) (packet : GeoLean.FEM.AnisotropicSource.Packet)
    (bits resultBits : ℕ) (document : Value) where
  candidate : OriginalHistory
  decoded : decodeOriginalHistory bits resultBits document = some candidate
  sameLaw : checkCandidateInput protocol alignment name base.history candidate.history = some ()
  result : Result
  replayed : candidate.replayEnclosure = some result
  horizon : result.final.time = time
  forcing : TransferConditions (candidateRegistration reg base.history candidate.history)
    packet candidate.history lower upper

def checkEndpoint {protocol : Value} {base : OriginalHistory} {lower upper time : ℚ} {name : String}
    {reg : FEMForcingTransfer.Registration}
    (row : ProjectedHistory protocol base.history reg lower upper time name)
    (alignment : Value) (packet : GeoLean.FEM.AnisotropicSource.Packet)
    (bits resultBits : ℕ) (document : Value) :
    Except EndpointRefusal (Endpoint (base := base) row alignment packet bits resultBits document) := do
  let some ⟨candidate, decoded⟩ := (decodeOriginalHistory bits resultBits document).attach | throw .original
  let .isTrue sameLaw := inferInstanceAs (Decidable
    (checkCandidateInput protocol alignment name base.history candidate.history = some ())) | throw .candidateLaw
  let some ⟨result, replayed⟩ := candidate.replayEnclosure.attach | throw .enclosure
  let .isTrue horizon := inferInstanceAs (Decidable (result.final.time = time)) | throw .horizon
  let .isTrue forcing := inferInstanceAs (Decidable (TransferConditions
    (candidateRegistration reg base.history candidate.history) packet candidate.history lower upper)) | throw .forcing
  return ⟨candidate, decoded, sameLaw, result, replayed, horizon, forcing⟩

theorem Endpoint.encloses {protocol : Value} {base : OriginalHistory}
    {lower upper time name reg alignment packet bits resultBits document}
    {row : ProjectedHistory protocol base.history reg lower upper time name}
    (endpoint : Endpoint (base := base) row alignment packet bits resultBits document)
    (fem : QoI packet lower upper)
    {candidate : OriginalHistory} {solution : ℝ → RealPoint}
    (decoded : decodeOriginalHistory bits resultBits document = some candidate)
    (trace : TrajectoryAt reg base candidate (FEMReservoirSampling.physicalOutput packet) solution) :
    (⟨row.bounds.slow.1, row.bounds.slow.2⟩ : Band).Contains (solution (time : ℝ)).1 ∧
    (⟨row.bounds.fast.1, row.bounds.fast.2⟩ : Band).Contains (solution (time : ℝ)).2 := by
  have same := Option.some.inj (decoded.symm.trans endpoint.decoded)
  subst candidate
  exact row.encloses endpoint.sameLaw endpoint.replayed endpoint.horizon endpoint.forcing fem trace

/-- The host independently measures the pins. These comparisons ensure that
the two original replays consume the same selected execution and fit. -/
def SameSelection (execution : List UInt8) (raw : OriginalRequest) (pins : Custody) (anchors : Anchors) : Prop :=
  execution = raw.inverse.protocol ∧ anchors.protocol = pins.inverse.protocol ∧
  anchors.alignment = pins.inverse.alignment ∧ anchors.packet = pins.inverse.femPacket ∧
  anchors.registration = pins.ageSources.forcing ∧ anchors.partitionDepth = pins.inverse.partitionDepth ∧
  anchors.posterior = pins.inverse.posterior

instance (execution : List UInt8) (raw : OriginalRequest) (pins : Custody) (anchors : Anchors) :
    Decidable (SameSelection execution raw pins anchors) := by
  unfold SameSelection
  infer_instance

structure Prepared (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) (execution : List UInt8) (anchors : Anchors) where
  selection : SameSelection execution raw pins anchors
  inverse : SharedAgeInverseInputs.Replayed
  accepted : SharedAgeInverseInputs.replay limits bits resultBits pins raw witnesses = some inverse
  forward : OriginalProjection limits bits execution raw.inverse.alignment pins.inverse.alignment
    pins.ageSources.forcing inverse.inputs.trajectory inverse.inputs.claim
  order : forward.projection.firstName = inverse.inputs.histories.first.name ∧
    forward.projection.secondName = inverse.inputs.histories.second.name
  first : Endpoint (base := inverse.inputs.trajectory.input) forward.projection.first forward.alignment
    inverse.inputs.context.packet inverse.inputs.context.bits inverse.inputs.context.resultBits
    inverse.inputs.histories.first.trajectory
  second : Endpoint (base := inverse.inputs.trajectory.input) forward.projection.second forward.alignment
    inverse.inputs.context.packet inverse.inputs.context.bits inverse.inputs.context.resultBits
    inverse.inputs.histories.second.trajectory

inductive Refusal where
  | selection
  | inverse
  | forward
  | historyOrder
  | first (reason : EndpointRefusal)
  | second (reason : EndpointRefusal)
  | forwardPublication
  | statisticalDesign
  | statistics (reason : CoupledForwardCoverage.Refusal)

def prepare (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) (execution : List UInt8) (anchors : Anchors) :
    Except Refusal (Prepared limits bits resultBits pins raw witnesses execution anchors) := do
  let .isTrue selected := inferInstanceAs (Decidable (SameSelection execution raw pins anchors)) | throw .selection
  let some ⟨inverse, accepted⟩ := (SharedAgeInverseInputs.replay limits bits resultBits pins raw witnesses).attach |
    throw .inverse
  let input := inverse.inputs
  let ctx := input.context
  let some forward := projectOriginal limits bits execution raw.inverse.alignment pins.inverse.alignment
    pins.ageSources.forcing input.trajectory input.claim | throw .forward
  let .isTrue order := inferInstanceAs (Decidable (forward.projection.firstName = input.histories.first.name ∧
    forward.projection.secondName = input.histories.second.name)) | throw .historyOrder
  let first ← (checkEndpoint (base := input.trajectory.input) forward.projection.first forward.alignment
    ctx.packet ctx.bits ctx.resultBits input.histories.first.trajectory).mapError .first
  let second ← (checkEndpoint (base := input.trajectory.input) forward.projection.second forward.alignment
    ctx.packet ctx.bits ctx.resultBits input.histories.second.trajectory).mapError .second
  return ⟨selected, inverse, accepted, forward, order, first, second⟩

variable {limits : Limits} {bits resultBits : ℕ} {pins : Custody} {raw : OriginalRequest}
variable {witnesses : Witnesses} {statistical : StatisticalOriginals}
variable {witness : GeoLean.RecordedRun.ConfirmationWords.Pins} {anchors : Anchors} {identification : List UInt8}

structure Checked (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) (statistical : StatisticalOriginals)
    (witness : GeoLean.RecordedRun.ConfirmationWords.Pins) (anchors : Anchors) (identification : List UInt8) where
  study : Prepared limits bits resultBits pins raw witnesses statistical.execution anchors
  statistics : CoupledForwardCoverage.Checked statistical witness study.forward anchors
    study.inverse.result.projection.posterior identification

private def replayStatistics
    (study : Prepared limits bits resultBits pins raw witnesses statistical.execution anchors) :
    Except Refusal (CoupledForwardCoverage.Checked statistical witness study.forward anchors
      study.inverse.result.projection.posterior identification) :=
  (CoupledForwardCoverage.replay statistical witness study.forward anchors
    study.inverse.result.projection.posterior identification).mapError .statistics

def replay (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) (statistical : StatisticalOriginals)
    (witness : GeoLean.RecordedRun.ConfirmationWords.Pins) (anchors : Anchors) (identification : List UInt8) :
    Except Refusal (Checked limits bits resultBits pins raw witnesses statistical witness anchors identification) := do
  let study ← prepare limits bits resultBits pins raw witnesses statistical.execution anchors
  return ⟨study, ← replayStatistics study⟩

structure PublishedStudy (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) (statistical : StatisticalOriginals)
    (witness : GeoLean.RecordedRun.ConfirmationWords.Pins) (anchors : Anchors) (identification : List UInt8)
    (forwardPins : E2EForwardPublication.Custody) (forwardRaw : PublicationOriginals) where
  checked : Checked limits bits resultBits pins raw witnesses statistical witness anchors identification
  sameForcing : forwardPins.packet = anchors.packet ∧ forwardPins.samplingModel = anchors.samplingModel
  publication : Published checked.study.forward forwardPins forwardRaw

structure ReadyPublished (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) (execution procedure : List UInt8) (anchors : Anchors) (identification : List UInt8)
    (forwardPins : E2EForwardPublication.Custody) (forwardRaw : PublicationOriginals) where
  study : Prepared limits bits resultBits pins raw witnesses execution anchors
  sameForcing : forwardPins.packet = anchors.packet ∧ forwardPins.samplingModel = anchors.samplingModel
  publication : Published study.forward forwardPins forwardRaw
  design : CoupledForwardCoverage.Ready study.forward anchors study.inverse.result.projection.posterior
    procedure identification

def declaresCoupledLaw (limits : Limits) (publication : List UInt8) : Option Unit :=
  GeoLean.Wire.Fields.decodeBytes (fun report => do
    let .object fields := report | none
    let .object reservoirs ← GeoLean.Wire.Fields.field? fields "reservoirs" | none
    let .object forcing ← GeoLean.Wire.Fields.field? reservoirs "registered_reservoir_forcing" | none
    GeoLean.Wire.Fields.literal? E2EForwardPublication.ForcingLaw.coupled.tag
      (← GeoLean.Wire.Fields.field? forcing "kind")) publication limits

/-- Check the selected published physical and fitted design before any
statistical result, transcript, or confirmation outcome is supplied. -/
def preparePublished (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) (execution procedure : List UInt8) (anchors : Anchors) (identification : List UInt8)
    (forwardPins : E2EForwardPublication.Custody) (forwardRaw : PublicationOriginals) :
    Except Refusal (ReadyPublished limits bits resultBits pins raw witnesses execution procedure
      anchors identification forwardPins forwardRaw) :=
  if declaresCoupledLaw limits forwardRaw.publication ≠ some () then .error .forwardPublication
  else do
    let .isTrue sameForcing := inferInstanceAs (Decidable
      (forwardPins.packet = anchors.packet ∧ forwardPins.samplingModel = anchors.samplingModel)) |
      throw .forwardPublication
    let study ← prepare limits bits resultBits pins raw witnesses execution anchors
    let some publication := checkPublication study.forward forwardPins forwardRaw | throw .forwardPublication
    let some design := CoupledForwardCoverage.preflight study.forward anchors study.inverse.result.projection.posterior
      procedure identification | throw .statisticalDesign
    return ⟨study, sameForcing, publication, design⟩

theorem preparePublished_wrong_law_refused {execution procedure forwardPins forwardRaw}
    (denied : declaresCoupledLaw limits forwardRaw.publication ≠ some ()) :
    preparePublished limits bits resultBits pins raw witnesses execution procedure
      anchors identification forwardPins forwardRaw = .error .forwardPublication := by
  simp [preparePublished, denied]

def replayReadyPublished {forwardPins forwardRaw}
    (prepared : ReadyPublished limits bits resultBits pins raw witnesses statistical.execution statistical.procedure
      anchors identification forwardPins forwardRaw) :
    Except Refusal (PublishedStudy limits bits resultBits pins raw witnesses statistical witness anchors identification
      forwardPins forwardRaw) := do
  let statistics ← (CoupledForwardCoverage.replayReady prepared.design).mapError .statistics
  return ⟨⟨prepared.study, statistics⟩, prepared.sameForcing, prepared.publication⟩

def replayPublished (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) (statistical : StatisticalOriginals)
    (witness : GeoLean.RecordedRun.ConfirmationWords.Pins) (anchors : Anchors) (identification : List UInt8)
    (forwardPins : E2EForwardPublication.Custody) (forwardRaw : PublicationOriginals) :
    Except Refusal
      (PublishedStudy limits bits resultBits pins raw witnesses statistical witness anchors identification
        forwardPins forwardRaw) := do
  let prepared ← preparePublished limits bits resultBits pins raw witnesses statistical.execution statistical.procedure
    anchors identification forwardPins forwardRaw
  replayReadyPublished prepared

theorem replayReadyPublished_same_study {forwardPins forwardRaw}
    {prepared : ReadyPublished limits bits resultBits pins raw witnesses statistical.execution statistical.procedure
      anchors identification forwardPins forwardRaw}
    {published : PublishedStudy limits bits resultBits pins raw witnesses statistical witness anchors identification
      forwardPins forwardRaw}
    (accepted : replayReadyPublished prepared = .ok published) : published.checked.study = prepared.study := by
  cases opened : CoupledForwardCoverage.replayReady (raw := statistical) (witness := witness) prepared.design with
  | error reason =>
    simp [replayReadyPublished, opened, Except.mapError] at accepted
  | ok statistics =>
    simp [replayReadyPublished, opened, Except.mapError] at accepted
    rw [← accepted]

theorem PublishedStudy.published_reference {forwardPins forwardRaw}
    (published : PublishedStudy limits bits resultBits pins raw witnesses statistical witness anchors identification
      forwardPins forwardRaw) :
    published.publication.projection =
      reference published.checked.study.forward.projection published.checked.statistics.ready.model := by
  have model := Option.some.inj
    (published.publication.executionModel.symm.trans published.checked.statistics.ready.modelRead)
  exact published.publication.sameProjection.trans
    (congrArg (reference published.checked.study.forward.projection) model)

def FittedCoverageFor
    (study : Prepared limits bits resultBits pins raw witnesses statistical.execution anchors)
    (statistics : StatisticalReplay) (forward : E2EForwardPublication.Projection)
    (prior : List (String × ℚ))
    (retain : Words statistics.fitted.design → Fin statistics.fitted.design.params.count → Bool) :
    Prop :=
  let inverse := study.inverse
  let ctx := inverse.inputs.context
  let histories := inverse.inputs.histories
  let counts := inverse.inputs.counts witnesses
  OriginalPairTrajectories ctx.bits ctx.resultBits ctx.base histories.first.trajectory histories.second.trajectory
    ctx.registration (some ctx.groups) (FEMReservoirSampling.physicalOutput ctx.packet)
    (fun roster first second left right =>
      let readouts := pairedLikelihood histories.first.name histories.second.name roster first second left right
      let posterior := inverse.result.projection.posterior
      let weight := posteriorWeight histories counts prior readouts statistics.fitted.first
      SharedAgePosteriorPublication.PosteriorFor histories counts prior posterior readouts ∧
      0 < SharedAgePosteriorPublication.normalizer histories counts prior readouts ∧
      SimultaneousAt statistics forward weight left right retain)

def FittedCoverageAt
    (checked : Checked limits bits resultBits pins raw witnesses statistical witness anchors identification)
    (forward : E2EForwardPublication.Projection)
    (prior : List (String × ℚ))
    (retain : Words checked.statistics.result.fitted.design →
      Fin checked.statistics.result.fitted.design.params.count → Bool) : Prop :=
  FittedCoverageFor checked.study checked.statistics.result forward prior retain

abbrev FittedCoverage
    (checked : Checked limits bits resultBits pins raw witnesses statistical witness anchors identification)
    (prior : List (String × ℚ))
    (retain : Words checked.statistics.result.fitted.design → Fin checked.statistics.result.fitted.design.params.count → Bool) :
    Prop :=
  FittedCoverageAt checked (reference checked.study.forward.projection checked.statistics.ready.model) prior retain

/-- The statistical calculation is shared by the two forward enclosures.
Each caller supplies the registered terminal rows and their physical soundness. -/
theorem Prepared.coverage_of_endpoints
    (study : Prepared limits bits resultBits pins raw witnesses statistical.execution anchors)
    {statistics : StatisticalReplay} (evidence : StatisticalEvidence witness statistical limits statistics)
    (forecast : E2EForwardPublication.Projection)
    (matched : SharedStudyCoverage.Matches statistics.fitted forecast study.inverse.result.projection.posterior)
    (firstBox secondBox : Box)
    (terminals : forecast.terminals =
      [(study.forward.projection.firstName, firstBox.slow, firstBox.fast),
       (study.forward.projection.secondName, secondBox.slow, secondBox.fast)])
    (firstEnclosure :
      let input := study.inverse.inputs
      let ctx := input.context
      ∀ {candidate solution},
        decodeOriginalHistory ctx.bits ctx.resultBits input.histories.first.trajectory = some candidate →
        TrajectoryAt input.trajectory.registration input.trajectory.input candidate
          (FEMReservoirSampling.physicalOutput ctx.packet) solution →
        (⟨firstBox.slow.1, firstBox.slow.2⟩ : Band).Contains (solution (forecast.terminalTime : ℝ)).1 ∧
        (⟨firstBox.fast.1, firstBox.fast.2⟩ : Band).Contains (solution (forecast.terminalTime : ℝ)).2)
    (secondEnclosure :
      let input := study.inverse.inputs
      let ctx := input.context
      ∀ {candidate solution},
        decodeOriginalHistory ctx.bits ctx.resultBits input.histories.second.trajectory = some candidate →
        TrajectoryAt input.trajectory.registration input.trajectory.input candidate
          (FEMReservoirSampling.physicalOutput ctx.packet) solution →
        (⟨secondBox.slow.1, secondBox.slow.2⟩ : Band).Contains (solution (forecast.terminalTime : ℝ)).1 ∧
        (⟨secondBox.fast.1, secondBox.fast.2⟩ : Band).Contains (solution (forecast.terminalTime : ℝ)).2)
    (retain : Words statistics.fitted.design → Fin statistics.fitted.design.params.count → Bool) :
    statistics.published = expectedStatistics statistics.fitted.design statistics.counts ∧
    (19/20 : ℚ) ≤ statistics.published.coverage ∧
    ∃ prior, let ctx := study.inverse.inputs.context
      likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧
      FittedCoverageFor study statistics forecast prior retain := by
  let inverse := study.inverse
  let input := inverse.inputs
  let ctx := input.context
  let fit := statistics.fitted
  let forward := study.forward.projection
  have source := SharedAgeInverseInputs.replay_sources study.accepted
  have posteriorProof := (SharedAgeInverseInputs.replay_sound study.accepted).2.2.2.posterior
  obtain ⟨prior, priorRead, pair⟩ := posteriorProof.2.2
  have ⟨distinct, _, _, probabilities, rows, _⟩ := matched
  rw [terminals] at rows
  have order : forward.firstName = fit.first ∧ forward.secondName = fit.second := by
    have sameNames := congrArg (List.map Prod.fst) rows
    simpa [fittedTerminals, forward, fit] using sameNames
  have firstNamed : fit.first ∈ input.histories.names := by
    have same : input.histories.first.name = fit.first := study.order.1.symm.trans order.1
    rw [← same]
    simp [SharedAgePosteriorPublication.Histories.names]
  obtain ⟨base, first, second, roster, baseRead, firstRead, secondRead, groups, existsPair, posterior⟩ := pair
  have sameBase : base = input.trajectory.input := Option.some.inj (baseRead.symm.trans source.trajectory.original)
  subst base
  refine ⟨evidence.published_exact, evidence.minimum, prior, priorRead,
    _, first, second, roster, baseRead, firstRead, secondRead, groups, existsPair, ?_⟩
  intro left right leftLaw rightLaw
  have leftTrace : TrajectoryAt input.trajectory.registration input.trajectory.input first
      (FEMReservoirSampling.physicalOutput ctx.packet) left := by
    simpa only [source.sameRegistration] using leftLaw
  have rightTrace : TrajectoryAt input.trajectory.registration input.trajectory.input second
      (FEMReservoirSampling.physicalOutput ctx.packet) right := by
    simpa only [source.sameRegistration] using rightLaw
  have leftBound := firstEnclosure firstRead leftTrace
  have rightBound := secondEnclosure secondRead rightTrace
  let readouts := pairedLikelihood input.histories.first.name input.histories.second.name roster first second left right
  have posteriorFor : SharedAgePosteriorPublication.PosteriorFor input.histories
      (input.counts witnesses) prior inverse.result.projection.posterior readouts := posterior left right leftLaw rightLaw
  have posteriorRow : (fittedWeights fit).lookup fit.first =
      some (SharedStudyCoverage.Band.endpoints fit.design.posterior) := by
    simp [fittedWeights, SharedStudyCoverage.Band.endpoints]
  have positive := (posteriorWeight_in_row posteriorFor probabilities firstNamed posteriorRow).1
  refine ⟨posteriorFor, positive, ?_⟩
  let time := (forecast.terminalTime : ℝ)
  let weight := posteriorWeight input.histories (input.counts witnesses) prior readouts fit.first
  apply SharedStudyCoverage.coverage_of_matches evidence matched weight (left time).1 (left time).2
    (right time).1 (right time).2
  · exact fun _ selected _ row => (posteriorWeight_in_row posteriorFor selected firstNamed row).2
  · intro slow fast member
    simp only [terminals, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨_, rfl, rfl⟩ | ⟨wrong, _, _⟩
    · exact leftBound
    · exact (distinct (wrong.trans order.2)).elim
  · intro slow fast member
    simp only [terminals, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at member
    rcases member with ⟨wrong, _, _⟩ | ⟨_, rfl, rfl⟩
    · exact (distinct (wrong.trans order.1).symm).elim
    · exact rightBound

theorem Checked.coverage
    (checked : Checked limits bits resultBits pins raw witnesses statistical witness anchors identification)
    (retain : Words checked.statistics.result.fitted.design → Fin checked.statistics.result.fitted.design.params.count → Bool) :
    checked.statistics.result.published =
      expectedStatistics checked.statistics.result.fitted.design checked.statistics.result.counts ∧
    (19/20 : ℚ) ≤ checked.statistics.result.published.coverage ∧
    ∃ prior, let ctx := checked.study.inverse.inputs.context
      likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧ FittedCoverage checked prior retain := by
  let projection := checked.study.forward.projection
  let fem := (SharedAgeInverseInputs.replay_sources checked.study.accepted).fem.enclosures.continuumOutput
  exact checked.study.coverage_of_endpoints checked.statistics.evidence
    (reference projection checked.statistics.ready.model) checked.statistics.matches
    projection.first.bounds projection.second.bounds rfl
    (checked.study.first.encloses fem) (checked.study.second.encloses fem) retain

def PublishedStudy.Coverage {forwardPins forwardRaw}
    (published : PublishedStudy limits bits resultBits pins raw witnesses statistical witness anchors identification
      forwardPins forwardRaw)
    (retain : Words published.checked.statistics.result.fitted.design →
      Fin published.checked.statistics.result.fitted.design.params.count → Bool) : Prop :=
    (let result := published.checked.statistics.result
     result.published = expectedStatistics result.fitted.design result.counts ∧ (19/20 : ℚ) ≤ result.published.coverage) ∧
    ∃ prior, let ctx := published.checked.study.inverse.inputs.context
      likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧
      FittedCoverageAt published.checked published.publication.projection prior retain

theorem PublishedStudy.coverage {forwardPins forwardRaw}
    (published : PublishedStudy limits bits resultBits pins raw witnesses statistical witness anchors identification
      forwardPins forwardRaw)
    (retain : Words published.checked.statistics.result.fitted.design →
      Fin published.checked.statistics.result.fitted.design.params.count → Bool) : published.Coverage retain := by
  unfold PublishedStudy.Coverage
  rw [published.published_reference]
  obtain ⟨report, minimum, fit⟩ := published.checked.coverage retain
  exact ⟨⟨report, minimum⟩, fit⟩

#print axioms Endpoint.encloses
#print axioms Checked.coverage
#print axioms PublishedStudy.published_reference
#print axioms PublishedStudy.coverage
#print axioms replayReadyPublished_same_study
#print axioms preparePublished_wrong_law_refused

end GeoLean.Proof.CoupledStudyCoverage
