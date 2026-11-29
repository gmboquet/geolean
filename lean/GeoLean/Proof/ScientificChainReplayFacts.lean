import GeoLean.Proof.ScientificChainReplay

private theorem continueWithSome {α β : Type} (result : α) (next : α → Option β) :
    ((some result : Option α) >>= next) = next result := rfl

namespace GeoLean.Proof.ScientificChainSource

/-- The original investigation returns the assembled result when each original
    decoder has returned its selected dependent certificate. -/
theorem CheckedInvestigation.replay_eq_some_of_checks
    {hash selected source request limits bits physicsOriginal}
    {checked : Checked hash selected source request limits bits}
    (result : CheckedInvestigation checked physicsOriginal)
    (contextOk : checked.bindStudyContext = some result.context)
    (dependenciesOk : checked.bindDependencies = some result.dependencies)
    (uncertaintiesOk : checked.bindUncertainties = some result.uncertainties)
    (forcingOk : result.dependencies.bindForcing = some result.forcing)
    (physicsOk : result.forcing.bindAffinePhysics physicsOriginal = result.physics)
    (chronologyOk : result.dependencies.bindChronology result.uncertainties = some result.chronology)
    (calibrationOk : result.chronology.bindCalibration = some result.calibration)
    (fossilOk : result.dependencies.bindFossil result.uncertainties = some result.fossil)
    (fossilStudyOk : result.fossil.bindStudy = some result.fossilStudy)
    (historyOk : result.chronology.bindHistorical result.forcing = some result.history)
    (worldsOk : result.history.bindWorlds result.fossil = some result.worlds)
    (usefulOk : result.worlds.bindUsefulness = some result.useful) :
    checked.replayInvestigation physicsOriginal = some result := by
  cases result
  simp only [Checked.replayInvestigation, contextOk, continueWithSome, dependenciesOk,
    uncertaintiesOk, forcingOk, physicsOk, chronologyOk, calibrationOk, fossilOk, fossilStudyOk,
    historyOk, worldsOk, usefulOk]

#print axioms CheckedInvestigation.replay_eq_some_of_checks

end GeoLean.Proof.ScientificChainSource

namespace GeoLean.Proof.ScientificChainReplay

open GeoLean.Proof.ScientificChainSource
open GeoLean.Proof.ScientificChainMeasurements
open GeoLean.Proof.ControlledStudyOriginals (Pinned)

/-- The original replay preserves the exact witnesses produced by the passing
    guards and their physics-input pin. -/
theorem replay_eq_some_of_checks {hash selected source request physics originals limits bits}
    (result : Replayed hash selected source request physics originals limits bits)
    (sourceOk : bind hash selected source request limits bits = some result.checked)
    (investigationOk : result.checked.replayInvestigation physics = some result.assessment)
    (acquisitionsOk : bindAcquisitions result.assessment originals = some result.acquisitions)
    (propagationOk : ScientificChainPropagation.bind result.assessment result.acquisitions = some result.propagated) :
    replay hash selected source request physics originals limits bits = some result := by
  cases result with
  | mk checked assessment physicsPin acquisitions propagated =>
    have passed : inferInstanceAs (Decidable (Pinned hash physics assessment.dependencies.measured.physics))
        = .isTrue physicsPin := by
      generalize inferInstanceAs (Decidable (Pinned hash physics assessment.dependencies.measured.physics)) = decision
      cases decision with
      | isTrue _ => rfl
      | isFalse refused => exact False.elim (refused physicsPin)
    simp only [replay, sourceOk, continueWithSome, investigationOk, passed, acquisitionsOk, propagationOk]

#print axioms replay_eq_some_of_checks

end GeoLean.Proof.ScientificChainReplay
