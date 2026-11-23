import GeoLean.Historical.SharedStudyIdentification
import GeoLean.Statistics.SharedHistoryCoverage

/-! The direct fitted sampler uses exactly the posterior and physical bands
from the common forward and inverse study. Host custody measures digest pins. -/
namespace GeoLean.Statistics.SharedStudyCoverage

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Dynamics SharedHistoryCoverage
open ForcedSharedAgeSupport.InversePublication (PosteriorProjection)
open MeasureTheory

private def member? (value : Value) (key : String) : Option Value :=
  match value with
  | .object fields => field? fields key
  | _ => none

private def band? (value : Value) : Option (ℚ × ℚ) := do
  let fields ← object? ["lower", "upper"] value
  let lo ← field? fields "lower" >>= rational? 8192
  let hi ← field? fields "upper" >>= rational? 8192
  guard (lo ≤ hi)
  return (lo, hi)

def Band.endpoints (b : Band) : ℚ × ℚ := (b.lower, b.upper)

def fittedWeights (fitted : FittedDesign) : List (String × (ℚ × ℚ)) :=
  let p := fitted.design.posterior
  [(fitted.first, (p.lower, p.upper)), (fitted.second, (1 - p.upper, 1 - p.lower))]

def fittedTerminals (fitted : FittedDesign) : List (String × (ℚ × ℚ) × (ℚ × ℚ)) :=
  let d := fitted.design
  [(fitted.first, Band.endpoints (d.first 1), Band.endpoints (d.first 2)),
    (fitted.second, Band.endpoints (d.second 1), Band.endpoints (d.second 2))]

/-- Exact midpoint rounding for the registered direct sampler. At half a
grid step the even index wins, including at the boundary of the unit grid. -/
def nearestEven (x : ℚ) : ℤ :=
  let lo := Int.floor x
  let delta := x - (lo : ℚ)
  if delta < 1/2 ∨ (delta = 1/2 ∧ lo % 2 = 0) then lo else lo + 1

def fittedCut (fitted : FittedDesign) : ℤ :=
  nearestEven ((fitted.design.posterior.midpoint : ℚ) * (grid : ℚ))

def Matches (fitted : FittedDesign) (forward : E2EForwardPublication.Projection)
    (posterior : PosteriorProjection) : Prop :=
  fitted.first ≠ fitted.second ∧
  posterior.status = "BOUNDED" ∧ 0 < posterior.normalizer.1 ∧
  posterior.historyProbabilities = some (fittedWeights fitted) ∧
  forward.terminals = fittedTerminals fitted ∧
  Band.endpoints (fitted.design.first 0) = (forward.mean, forward.mean) ∧
  Band.endpoints (fitted.design.second 0) = (forward.mean, forward.mean) ∧
  Band.endpoints (fitted.design.first 3) = (1, 1) ∧
  Band.endpoints (fitted.design.second 3) = (0, 0) ∧
  (fitted.design.cut : ℤ) = fittedCut fitted

instance (fitted : FittedDesign) (forward : E2EForwardPublication.Projection) (posterior : PosteriorProjection) :
    Decidable (Matches fitted forward posterior) := by
  unfold Matches
  infer_instance

structure Anchors where
  protocol : String
  alignment : String
  packet : String
  registration : String
  samplingModel : String
  reservoirModel : String
  posterior : String
  proposal : String
  partitionDepth : Nat
  slowForcing : Bool
  scale : ℚ
  effectiveGain : ℚ

private def checkHistories (fitted : FittedDesign) (value : Value) : Option Unit := do
  let .array [.string first, .string second] := value | none
  guard (first = fitted.first ∧ second = fitted.second)

def expectedFit (anchors : Anchors) (fitted : FittedDesign) (posterior : PosteriorProjection)
    (identification : Value) : Option Unit := do
  let fit ← member? identification "fitted_shared_age_posterior"
  literal? "scicert-e2e-shared-age-fitted-posterior/1" (← member? fit "format")
  literal? "fitted-posterior-sampler/v1" (← member? fit "target_projection")
  literal? "BOUNDED" (← member? fit "status")
  literal? anchors.packet (← member? fit "continuum_fem_packet_sha256")
  literal? anchors.alignment (← member? fit "alignment_sha256")
  let .bool false := (← member? fit "confirmation_used_in_posterior") | none
  let depth ← member? fit "continuum_dyadic_depth" >>= natural? 65536
  let mass ← member? fit "normalizer" >>= band?
  guard (depth = anchors.partitionDepth ∧ mass = posterior.normalizer)
  let probabilities ← object? [fitted.first, fitted.second] (← member? fit "history_probabilities")
  let first ← field? probabilities fitted.first >>= band?
  let second ← field? probabilities fitted.second >>= band?
  guard ([(fitted.first, first), (fitted.second, second)] = fittedWeights fitted)

def samplerSource (anchors : Anchors) (fitted : FittedDesign) (procedure : Value) : Option (Value × Value) := do
  literal? "scicert-e2e-controlled-statistical-procedure/0.5" (← member? procedure "format")
  literal? anchors.protocol (← member? procedure "protocol_sha256")
  let law ← member? procedure "law"
  let sampler ← member? law "posterior_projection"
  literal? "fitted-posterior-sampler/v1" (← member? sampler "source_fit")
  literal? anchors.posterior (← member? sampler "fit_sha256")
  literal? anchors.reservoirModel (← member? sampler "reservoir_model_sha256")
  checkHistories fitted (← member? sampler "history_order")
  return (law, sampler)

def expectedTransport (anchors : Anchors) (fitted : FittedDesign) (law : Value) : Option Unit := do
  let target ← member? law "shared_age_target_projection"
  literal? "scicert-e2e-shared-age-target-projection/1" (← member? target "format")
  literal? "WITHIN_FROZEN_TRANSPORT" (← member? target "status")
  literal? anchors.posterior (← member? target "posterior_sha256")
  literal? anchors.proposal (← member? target "proposal_sha256")
  literal? anchors.packet (← member? target "continuum_fem_packet_sha256")
  checkHistories fitted (← member? target "history_order")
  let depth ← member? target "continuum_dyadic_depth" >>= natural? 65536
  let limit ← member? target "frozen_transport_limit" >>= rational? 8192
  let error ← member? target "posterior_to_proposal_transport_upper" >>= rational? 8192
  let best ← member? target "best_grid_transport_upper" >>= rational? 8192
  let p := fitted.design.posterior
  let weight := fitted.design.gridProbability
  guard (depth = anchors.partitionDepth ∧ limit = fitted.design.transport ∧ error = best ∧
    error = max (weight - p.lower) (p.upper - weight) ∧ error ≤ limit)

def expectedForcing (anchors : Anchors) (forward : E2EForwardPublication.Projection)
    (sampler : Value) (kind : String) : Option Unit := do
  let time ← member? sampler "terminal_time" >>= rational? 8192
  let forcing ← member? sampler "registered_reservoir_forcing"
  literal? kind (← member? forcing "kind")
  literal? anchors.packet (← member? forcing "fem_packet_sha256")
  literal? anchors.registration (← member? forcing "registration_sha256")
  literal? anchors.samplingModel (← member? forcing "sampling_model_sha256")
  literal? (if anchors.slowForcing then "slow" else "fast") (← member? forcing "component")
  let scale ← member? forcing "scale" >>= rational? 8192
  let gain ← member? forcing "effective_gain" >>= rational? 8192
  let continuum ← member? forcing "continuum_qoi_enclosure" >>= band?
  let shift ← member? forcing "shared_derivative_shift_enclosure" >>= band?
  guard (time = forward.terminalTime ∧ scale = anchors.scale ∧ gain = anchors.effectiveGain ∧
    continuum = forward.continuum ∧ shift = forward.derivativeShift)

private def expectedSampler (anchors : Anchors) (fitted : FittedDesign) (forward : E2EForwardPublication.Projection)
    (procedure : Value) : Option Unit := do
  let (law, sampler) ← samplerSource anchors fitted procedure
  expectedForcing anchors forward sampler "scaled-centered-fem-forcing-to-reservoir/v1"
  expectedTransport anchors fitted law

def bindDesign (anchors : Anchors) (fitted : FittedDesign) (forward : E2EForwardPublication.Projection)
    (posterior : PosteriorProjection) (procedure identification : Value) : Option Unit := do
  guard (Matches fitted forward posterior)
  expectedFit anchors fitted posterior identification
  expectedSampler anchors fitted forward procedure

theorem bindDesign_sound {anchors fitted forward posterior procedure identification}
    (checked : bindDesign anchors fitted forward posterior procedure identification = some ()) :
    Matches fitted forward posterior ∧ expectedFit anchors fitted posterior identification = some () ∧
      expectedSampler anchors fitted forward procedure = some () := by
  obtain ⟨_, matched, rest⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨read, fit, sampler⟩ := Option.bind_eq_some_iff.mp rest
  cases read
  exact ⟨by simpa [guard] using matched, fit, sampler⟩

structure Pins where
  identification : Historical.SharedStudyIdentification.Custody
  witness : RecordedRun.ConfirmationWords.Pins
  proposal : String

def Pins.anchors (pins : Pins) (registration : FEMForcingTransfer.Registration) : Anchors :=
  let forward := pins.identification.forward
  let inverse := pins.identification.inverse.inverse
  ⟨inverse.protocol, inverse.alignment, inverse.femPacket, forward.registration, forward.samplingModel,
    forward.reservoirModel, inverse.posterior, pins.proposal, inverse.partitionDepth,
    registration.slowForcing, registration.samplingScale, registration.samplingScale * registration.gain⟩

structure Originals where
  study : Historical.SharedStudyIdentification.Originals
  statistics : StatisticalOriginals

structure Replayed where
  study : Historical.SharedStudyIdentification.Replayed
  statistics : StatisticalReplay

/-- Consume one byte-identical execution scope and reuse both existing kernel
replays. Host-side file selection supplies the measured proposal anchor. -/
def replay (limits : Limits) (bits resultBits : Nat) (pins : Pins) (raw : Originals)
    (witnesses : SharedAgeInverseInputs.Witnesses) : Option Replayed := do
  guard (raw.study.forward.execution = raw.statistics.execution)
  let study ← Historical.SharedStudyIdentification.replay limits bits resultBits pins.identification raw.study witnesses
  let statistics ← (replayWitnessedStatistics pins.witness raw.statistics limits).toOption
  let procedure ← decodeBytes some raw.statistics.procedure limits
  bindDesign (pins.anchors study.forward.registration) statistics.fitted study.forward.forward.projection
    study.inverse.result.projection.posterior
    procedure study.identification
  return ⟨study, statistics⟩

structure Evidence (limits : Limits) (bits resultBits : Nat) (pins : Pins) (raw : Originals)
    (witnesses : SharedAgeInverseInputs.Witnesses) (result : Replayed) : Prop where
  sameExecution : raw.study.forward.execution = raw.statistics.execution
  study : Historical.SharedStudyIdentification.Consequences limits bits resultBits pins.identification raw.study witnesses result.study
  statistics : StatisticalEvidence pins.witness raw.statistics limits result.statistics
  agrees : Matches result.statistics.fitted result.study.forward.forward.projection result.study.inverse.result.projection.posterior
  designSource : ∃ procedure,
    Grammar.ByteDocument raw.statistics.procedure procedure ∧ Grammar.Admissible limits raw.statistics.procedure procedure ∧
    bindDesign (pins.anchors result.study.forward.registration) result.statistics.fitted result.study.forward.forward.projection
      result.study.inverse.result.projection.posterior procedure result.study.identification = some ()

theorem replay_sound {limits bits resultBits pins raw witnesses result}
    (accepted : replay limits bits resultBits pins raw witnesses = some result) :
    Evidence limits bits resultBits pins raw witnesses result := by
  obtain ⟨_, sameExecution, rest⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨study, studyRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨statistics, statisticsRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨procedure, procedureRead, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨matched, boundDesign, returned⟩ := Option.bind_eq_some_iff.mp rest
  cases matched
  cases Option.some.inj returned
  have same : raw.study.forward.execution = raw.statistics.execution := by simpa [guard] using sameExecution
  have statOk : replayWitnessedStatistics pins.witness raw.statistics limits = .ok statistics := by
    cases check : replayWitnessedStatistics pins.witness raw.statistics limits with
    | error reason => simp [check, Except.toOption] at statisticsRead
    | ok found => simpa [check, Except.toOption] using statisticsRead
  have intervals := replayWitnessedStatistics_sound statOk
  obtain ⟨document, original, bounded, sameProcedure⟩ := decodeBytes_sound procedureRead
  cases Option.some.inj sameProcedure
  exact ⟨same, Historical.SharedStudyIdentification.replay_sound studyRead, intervals,
    (bindDesign_sound boundDesign).1, procedure, original, bounded, boundDesign⟩

theorem foreign_execution_refused {limits bits resultBits pins raw witnesses}
    (different : raw.study.forward.execution ≠ raw.statistics.execution) :
    replay limits bits resultBits pins raw witnesses = none := by
  simp [replay, guard, different]

def physicalValues (mean slow fast indicator : ℝ) : Target → ℝ := ![mean, slow, fast, indicator]

private theorem pointContained {band : Band} {x : ℚ} (same : Band.endpoints band = (x, x)) :
    band.Contains (x : ℝ) := by
  have lo := congrArg Prod.fst same
  have hi := congrArg Prod.snd same
  simp only [Band.endpoints] at lo hi
  simp [Band.Contains, lo, hi]

/-- Interpret the conditional bound at the same posterior weight and
physical targets warranted by the selected study's checked reference rows. -/
theorem coverage_of_matches {pins raw limits result forward posterior}
    (checked : StatisticalEvidence pins raw limits result)
    (matched : Matches result.fitted forward posterior)
    (weight slowFirst fastFirst slowSecond fastSecond : ℝ)
    (weightRef : ∀ table, posterior.historyProbabilities = some table →
      ∀ band, table.lookup result.fitted.first = some band →
        (band.1 : ℝ) ≤ weight ∧ weight ≤ (band.2 : ℝ))
    (firstRef : ∀ slow fast, (result.fitted.first, slow, fast) ∈ forward.terminals →
      (⟨slow.1, slow.2⟩ : Band).Contains slowFirst ∧ (⟨fast.1, fast.2⟩ : Band).Contains fastFirst)
    (secondRef : ∀ slow fast, (result.fitted.second, slow, fast) ∈ forward.terminals →
      (⟨slow.1, slow.2⟩ : Band).Contains slowSecond ∧ (⟨fast.1, fast.2⟩ : Band).Contains fastSecond)
    (retain : Words result.fitted.design → Fin result.fitted.design.params.count → Bool) :
    let d := result.fitted.design
    let mean := (forward.mean : ℝ)
    (result.published.coverage : ℝ) ≤ (law d.params.count).real {words | ∀ j,
      (report d (tally d words (retain words)) j).interval.Contains (mix weight
        (physicalValues mean slowFirst fastFirst 1 j) (physicalValues mean slowSecond fastSecond 0 j))} := by
  let fitted := result.fitted
  let d := fitted.design
  obtain ⟨_, _, _, probabilities, terminals, diffusionFirst, diffusionSecond, indicatorFirst, indicatorSecond, _⟩ := matched
  have posteriorRef : d.posterior.Contains weight :=
    weightRef (fittedWeights fitted) probabilities (Band.endpoints d.posterior) (by simp [fittedWeights, Band.endpoints, fitted, d])
  obtain ⟨firstSlow, firstFast⟩ := firstRef (Band.endpoints (d.first 1)) (Band.endpoints (d.first 2))
    (by rw [terminals]; simp [fittedTerminals, fitted, d])
  obtain ⟨secondSlow, secondFast⟩ := secondRef (Band.endpoints (d.second 1)) (Band.endpoints (d.second 2))
    (by rw [terminals]; simp [fittedTerminals, fitted, d])
  apply checked.conditional_coverage weight _ _ posteriorRef ?_ retain
  intro j
  fin_cases j
  · exact ⟨pointContained diffusionFirst, pointContained diffusionSecond⟩
  · exact ⟨firstSlow, secondSlow⟩
  · exact ⟨firstFast, secondFast⟩
  · exact ⟨by simpa [physicalValues] using pointContained indicatorFirst,
      by simpa [physicalValues] using pointContained indicatorSecond⟩

theorem Evidence.coverage_at_references {limits bits resultBits pins raw witnesses result}
    (checked : Evidence limits bits resultBits pins raw witnesses result)
    (weight slowFirst fastFirst slowSecond fastSecond : ℝ)
    (weightRef : ∀ table, result.study.inverse.result.projection.posterior.historyProbabilities = some table →
      ∀ band, table.lookup result.statistics.fitted.first = some band →
        (band.1 : ℝ) ≤ weight ∧ weight ≤ (band.2 : ℝ))
    (firstRef : ∀ slow fast, (result.statistics.fitted.first, slow, fast) ∈ result.study.forward.forward.projection.terminals →
      (⟨slow.1, slow.2⟩ : Band).Contains slowFirst ∧ (⟨fast.1, fast.2⟩ : Band).Contains fastFirst)
    (secondRef : ∀ slow fast, (result.statistics.fitted.second, slow, fast) ∈ result.study.forward.forward.projection.terminals →
      (⟨slow.1, slow.2⟩ : Band).Contains slowSecond ∧ (⟨fast.1, fast.2⟩ : Band).Contains fastSecond)
    (retain : Words result.statistics.fitted.design → Fin result.statistics.fitted.design.params.count → Bool) :
    let d := result.statistics.fitted.design
    let mean := (result.study.forward.forward.projection.mean : ℝ)
    (result.statistics.published.coverage : ℝ) ≤ (law d.params.count).real {words | ∀ j,
      (report d (tally d words (retain words)) j).interval.Contains (mix weight
        (physicalValues mean slowFirst fastFirst 1 j) (physicalValues mean slowSecond fastSecond 0 j))} :=
  coverage_of_matches checked.statistics checked.agrees weight slowFirst fastFirst slowSecond fastSecond
    weightRef firstRef secondRef retain

#print axioms bindDesign_sound
#print axioms replay_sound
#print axioms foreign_execution_refused
#print axioms Evidence.coverage_at_references

end GeoLean.Statistics.SharedStudyCoverage
