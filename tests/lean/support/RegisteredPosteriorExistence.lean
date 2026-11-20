import RegisteredFittedPosterior
import GeoLean.Dynamics.AffineForcedFlow

namespace RegisteredPosteriorExistence

open GeoLean.FEM
open MixedSquareProblem (problem source weak_solution_exists)
open GeoLean.Dynamics.ForcedMultirateHistory
open GeoLean.Dynamics.FEMForcingTransfer (FollowsConstant)
open GeoLean.Dynamics.AffineForcedFlow (exists_history_solution)
open GeoLean.Statistics.E2EJointFittedModes
open GeoLean.Statistics.E2ERegisteredPosterior (priorWeight)
open GeoLean.UQ.CalibratedPosteriorBounds
open RegisteredFittedPosterior

private theorem qoiPresent : MixedSquareInput.packet.qoi.isSome := by decide +kernel
private def qoi := MixedSquareInput.packet.qoi.get qoiPresent
private theorem selected : MixedSquareInput.packet.qoi = some qoi :=
  Option.eq_some_of_isSome qoiPresent

private noncomputable def forcing : ℝ :=
  trajectory.registration.transferReal (MixedSquareQoI.output qoi
    ((problem (source MixedSquareInput.packet)).value (weak_solution_exists (source MixedSquareInput.packet))))

private theorem traced :
    trajectory.input.history.checkTrace = some (trajectory.trace, trajectory.result) := by
  obtain ⟨r, replay, _⟩ := Option.map_eq_some_iff.mp RegisteredCouplingInput.publicationAccepted
  have present : RegisteredCouplingInput.checked.isSome := by simp [replay]
  have accepted : RegisteredCouplingInput.checked = some trajectory :=
    Option.eq_some_of_isSome present
  exact OriginalHistory.replayTrace_checked
    (GeoLean.Dynamics.RegisteredFEMPublication.replay_sound accepted).trace

/-- There is an actual registered affine evolution with a positive,
enclosed posterior normalizer. Its probabilities come from the same
history-mode integrals checked in the original-input proof. -/
theorem fittedPosteriorExists :
    ∃ solution : ℝ → RealPoint,
      dist trajectory.input.history.initial.value.real (solution (trajectory.input.history.initial.time : ℝ)) ≤
        (trajectory.input.history.initial.numerical : ℝ) ∧
      (∀ entry ∈ trajectory.input.history.stages, FollowsConstant trajectory.input.history.model
        trajectory.registration.slowForcing entry.1 solution forcing) ∧
      0 < evidenceMass solution ∧ MassBound evidenceBand (evidenceMass solution) ∧
      (∀ h, Contains (historyProbabilityBand ControlledObservationInput.requested ControlledObservationInput.terms
          ControlledObservationInput.modes priorWeight certifiedBands h)
        (weightedMass ((components ControlledObservationInput.terms ControlledObservationInput.modes).filter
          (fun c => c.1 == h)) (fun c => priorWeight c.1)
          (componentMass ControlledObservationInput.terms (likelihood solution)) / evidenceMass solution)) ∧
      (∀ c ∈ components ControlledObservationInput.terms ControlledObservationInput.modes,
        Contains (componentProbabilityBand ControlledObservationInput.requested ControlledObservationInput.terms
          ControlledObservationInput.modes priorWeight certifiedBands c)
          ((priorWeight c.1 : ℝ) * componentMass ControlledObservationInput.terms (likelihood solution) c /
            evidenceMass solution)) := by
  have conditions := (History.trace_view traced).1
  obtain ⟨solution, initial, laws⟩ := exists_history_solution trajectory.input.history
    trajectory.registration.slowForcing forcing conditions.2.2.2.2.2.1
  exact ⟨solution, initial, laws, (fittedPosterior selected solution initial laws).2.2⟩

#print axioms fittedPosteriorExists

end RegisteredPosteriorExistence
