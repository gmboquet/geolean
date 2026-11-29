import GeoLean.Proof.ScientificChainPropagation
import Lean.Data.Json

/-! Original-input replay and its report projection. The supplied digest
function is resolved from verifier-measured byte preimages. -/
namespace GeoLean.Proof.ScientificChainReplay

open GeoLean.Proof.ScientificChainSource
open GeoLean.Proof.ScientificChainMeasurements
open GeoLean.Proof.ControlledStudyOriginals (Hasher Pinned)
open GeoLean.Wire Lean

structure Replayed (hash : Hasher) (selected : String) (source request physics : List UInt8)
    (originals : Originals) (limits : Limits) (bits : Nat) where
  checked : Checked hash selected source request limits bits
  assessment : CheckedInvestigation checked physics
  physicsPin : Pinned hash physics assessment.dependencies.measured.physics
  acquisitions : CheckedAcquisitions assessment originals
  propagated : Option ScientificChainPropagation.Result

def replay (hash : Hasher) (selected : String) (source request physics : List UInt8)
    (originals : Originals) (limits : Limits) (bits : Nat) :
    Option (Replayed hash selected source request physics originals limits bits) := do
  let checked ← bind hash selected source request limits bits
  let assessment ← checked.replayInvestigation physics
  let .isTrue pinned := inferInstanceAs
    (Decidable (Pinned hash physics assessment.dependencies.measured.physics)) | none
  let acquisitions ← bindAcquisitions assessment originals
  let propagated ← ScientificChainPropagation.bind assessment acquisitions
  some ⟨checked, assessment, pinned, acquisitions, propagated⟩

private def rational (value : ℚ) : Json :=
  .str (toString value.num ++ "/" ++ toString value.den)

private def interval (value : GeoLean.UQ.HistoricalUQ.Interval) : Json :=
  Json.mkObj [("lower", rational value.lower), ("upper", rational value.upper)]

private def sampling : Sampling → Json
  | .actual => .str "actual"
  | .hypothetical => .str "hypothetical"
  | .synthetic => .str "synthetic"

private def purpose : RewardScope → String
  | .conditionalFeedback => "model-conditional-scientific-feedback/v1"
  | .empiricalDiscovery => "empirical-scientific-discovery/v1"
  | .productionDecision => "production-decision/v1"
  | .trainingReward => "training-reward/v1"

private def obligation : ScientificObligation → String
  | .coupledPhysicsAccuracy => "coupled_physics_accuracy"
  | .chronologyObservationContradiction => "chronology_observation_contradiction"
  | .chronologyCalibrationPrediction => "chronology_calibration_prediction_misses_inference_age"
  | .fossilObservationContradiction => "fossil_observation_contradiction"
  | .emptyIdentifiedWorldClass => "empty_identified_world_class"
  | .taskUsefulAccuracyThreshold => "task_useful_accuracy_threshold"
  | .originalMeasurementBinding => "original_measurement_binding"

private def measuredRole : Role → String
  | .dated => "dated-chronology"
  | .fossil => "fossil-observations"
  | .climateProxy => "climate-proxy"

private def roleRow (entry : Row) : Json :=
  Json.mkObj [("role", .str (measuredRole entry.role)), ("record_id", .str entry.id),
    ("partition", .str entry.partition), ("measurement_replayed", .bool entry.measurement),
    ("content_digests", toJson ((entry.content.map Content.identities).getD []))]

private def climateRow (proxy : ClimateProxy) : Json :=
  Json.mkObj [("record_id", .str proxy.row.id), ("partition", .str proxy.row.partition),
    ("content_digests", toJson ((proxy.row.content.map Content.identities).getD [])),
    ("support", .str proxy.support), ("time_unit", .str "s"), ("time_datum", .str proxy.timeDatum),
    ("age", .arr #[rational proxy.age.lower, rational proxy.age.upper]),
    ("observed_model_interval", interval proxy.observedModelInterval)]

private def recoveredRow (entry : GeoLean.Proof.FossilObservationSource.Observation) : Json :=
  let content := match entry.recovery with
    | .missing => [("observed_count_interval", Json.null), ("support_mass", Json.null),
        ("classification_compatible", Json.null)]
    | .recovered observed _ support classification =>
      [("observed_count_interval", Json.mkObj [("lower", toJson observed.lower), ("upper", toJson observed.upper)]),
        ("support_mass", rational support), ("classification_compatible", toJson classification)]
  Json.mkObj (("record_id", .str entry.id) :: ("compatible", toJson entry.recovery.compatible) :: content)

private def forcingRow (endpoint : ForcingEndpoint) : Json :=
  Json.mkObj [("stage_index", toJson endpoint.coordinate.stage),
    ("micro_state_index", toJson endpoint.coordinate.microState),
    ("time", rational endpoint.time), ("fast_state", rational endpoint.fastState),
    ("mapped_forcing", rational endpoint.observationForcing), ("source_digest", .str endpoint.observationSource)]

private def usefulness : Usefulness → (Json × Json)
  | .emptyWorldClass => (.str "EMPTY", .null)
  | .tooWide width => (.str "OVER_WIDE", rational width)
  | .withinLimit width => (.str "WITHIN_LIMIT", rational width)

private def Replayed.unmet {hash selected source request physics originals limits bits}
    (result : Replayed hash selected source request physics originals limits bits) : List String :=
  let nominal := measuredObligations result.assessment result.acquisitions
  match result.propagated with
  | none => nominal.map obligation
  | some target =>
    let scientific := (nominal.filter (fun item => item != .emptyIdentifiedWorldClass &&
      item != .taskUsefulAccuracyThreshold && item != .originalMeasurementBinding)).map obligation
    let exclusions := if target.uncheckedExclusions.isEmpty then [] else ["discriminator_bounds_over_propagated_forcing_domain"]
    let targetLimits := match target.usefulness result.checked.claim.maximumUsefulWidth with
      | .emptyWorldClass => [obligation .emptyIdentifiedWorldClass]
      | .tooWide _ => [obligation .taskUsefulAccuracyThreshold]
      | .withinLimit _ => []
    scientific ++ exclusions ++ targetLimits ++
      ((nominal.filter (. == .originalMeasurementBinding)).map obligation)

private def Replayed.reportEligible {hash selected source request physics originals limits bits}
    (result : Replayed hash selected source request physics originals limits bits) (scope : RewardScope) : Bool :=
  scope == .conditionalFeedback && result.unmet.isEmpty

/-- Report the checked conditional result and retained adverse evidence. -/
def Replayed.report {hash selected source request physics originals limits bits}
    (result : Replayed hash selected source request physics originals limits bits) : Json :=
  let assessment := result.assessment
  let target := result.checked.claim
  let forcing := assessment.forcing.projection
  let fossil := assessment.fossilStudy.projection.report
  let decision := assessment.worlds.projection.decision
  let (retained, enclosure, decision) := match result.propagated with
    | none => (decision.retained, decision.targetEnclosure, assessment.useful.decision)
    | some transported => (transported.retained, transported.targetEnclosure, transported.usefulness target.maximumUsefulWidth)
  let (useful, width) := usefulness decision
  let requested := assessment.useful.requested
  let scopes := [RewardScope.conditionalFeedback, .empiricalDiscovery, .productionDecision, .trainingReward]
  let unmet := result.unmet
  let accuratePhysics := assessment.physics.filter (fun proof => proof.schedule.accuracyMet)
  let transported := result.propagated.toList.flatMap fun projection =>
    assessment.physics.toList.flatMap fun proof => [
      ("forcing_transport", projection.forcingReport forcing proof.schedule.last.next.totalError proof.schedule.accuracyMet),
      ("propagated_target", projection.targetReport target)]
  Json.mkObj ([
    ("status", .str "OPEN"),
    ("resolution", .str (if unmet.isEmpty then "SOURCE_PREMISES_REQUIRED" else "UNMET_SCIENTIFIC_OBLIGATIONS")),
    ("request_id", .str target.id), ("study_sampling", sampling target.sampling),
    ("target_id", .str target.target), ("horizon_id", .str target.horizon.id),
    ("horizon", Json.mkObj [("start", rational target.horizon.start), ("end", rational target.horizon.finish)]),
    ("branch_digests", Json.mkObj (SupportRole.roster.map fun role =>
      (role.name, .str (assessment.dependencies.measured.get role)))),
    ("shared_error_groups", toJson assessment.uncertainties.rows.groups),
    ("inverse_forcing", forcingRow forcing.inverse), ("held_out_forcing", forcingRow forcing.heldOut),
    ("affine_accuracy_checked", .bool accuratePhysics.isSome),
    ("trajectory_error", (accuratePhysics.map (fun proof => rational proof.schedule.last.next.totalError)).getD .null),
    ("dated_controls_compatible", .bool assessment.calibration.projection.compatible),
    ("calibration_supports_inference", .bool assessment.calibration.supportsInference),
    ("fossil_observations", toJson (fossil.observations.map recoveredRow)),
    ("baseline_worlds", toJson assessment.worlds.projection.decision.baseline), ("retained_worlds", toJson retained),
    ("target_enclosure", (enclosure.map interval).getD .null),
    ("target_width", width), ("maximum_useful_width", rational target.maximumUsefulWidth),
    ("target_usefulness", useful), ("acquisitions", toJson (result.acquisitions.rows.map roleRow)),
    ("unmet_obligations", toJson unmet),
    ("requested_scope", .str (purpose requested.scope)),
    ("requested_eligible", .bool (result.reportEligible requested.scope)),
    ("eligible_scopes", Json.mkObj (scopes.map fun scope =>
      (purpose scope, .bool (result.reportEligible scope))))] ++
    result.acquisitions.projection.climateProxy.toList.map (fun proxy => ("climate_proxy", climateRow proxy)) ++ transported)

theorem Replayed.original_identity {hash selected source request physics originals limits bits}
    (result : Replayed hash selected source request physics originals limits bits) :
    Pinned hash source result.checked.declared.source ∧ Pinned hash request selected ∧
      Pinned hash physics result.assessment.dependencies.measured.physics :=
  ⟨result.checked.sourcePinned, result.checked.requestPinned, result.physicsPin⟩

theorem Replayed.report_premises {hash selected source request physics originals limits bits}
    (result : Replayed hash selected source request physics originals limits bits) :
    (result.checked.requiresMeasurements = true →
      ∀ row ∈ result.acquisitions.rows, row.measurement = true) ∧
    (∀ scope, result.reportEligible scope = true →
      scope = .conditionalFeedback) := by
  refine ⟨result.acquisitions.source_meaning.2.2, ?_⟩
  intro scope accepted
  simp [Replayed.reportEligible] at accepted
  exact accepted.1

#print axioms Replayed.original_identity
#print axioms Replayed.report_premises

end GeoLean.Proof.ScientificChainReplay
