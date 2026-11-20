import GeoLean.Statistics.E2ETrajectoryReadout

/-! The affine controlled study uses one calibrated continuous readout and
a separate original fitted-count product for each registered history. -/
namespace GeoLean.Statistics.E2ERegisteredPosterior

open GeoLean.FEM
open GeoLean.Dynamics.ForcedMultirateHistory (RealPoint)
open GeoLean.Dynamics.FEMForcingTransfer (FollowsConstant)
open GeoLean.Dynamics.RegisteredFEMPublication (Replay)
open MixedSquareProblem (problem source weak_solution_exists)
open GeoLean.UQ.AffinePolygonMoments (Band)
open GeoLean.UQ.CalibratedPosteriorBounds
open E2EAffineLikelihood (Line Mode)
open E2EJointFittedModes
open E2EObservationReplay (checkAffineSources)
open E2EFossilPosterior (FitChecks original_fitted_counts)
open E2ETrajectoryReadout
open MeasureTheory

/-- Constant prior density on each admitted history and mode. -/
def priorWeight (_ : String) : ℚ := 1

def readoutBand (r : Replay) (line : Line) (c : Component) : Band :=
  curveErrorBand line c.2 (modeRadius r.input.history.maps.1 line c.2 r.trace)

/-- Compose exact original fit/chronology factors with the continuum FEM
forcing and the checked publication's trajectory. The registered model's
initial-state and differential equations remain premises. -/
theorem original_fitted_posterior
    {pins protocolBytes contextBytes protocol context chronology fossils roster observations terms
      observationPublication bits resultBits registrationDigest affineDigest numerical request registration
      affine history publication packet fem r functional affineBytes readings readingsDigest line modes}
    (protocolSource : GeoLean.Wire.Grammar.ByteDocument protocolBytes protocol)
    (contextSource : GeoLean.Wire.Grammar.ByteDocument contextBytes context)
    (observed : E2EObservationReplay.Checks pins protocol context chronology fossils roster observations
      terms observationPublication)
    (fitted : FitChecks observationPublication terms)
    (affineSource : GeoLean.Wire.Grammar.ByteDocument affineBytes affine)
    (attachments : checkAffineSources protocol affineDigest readingsDigest affineBytes readings = some ())
    (decoded : E2EAffineLikelihood.reconstruct protocol chronology readings = some (line, modes))
    (femChecked : MixedSquareReplay.Checks bits numerical request packet fem)
    (checked : GeoLean.Dynamics.RegisteredFEMPublication.Checks bits resultBits registrationDigest affineDigest
      numerical registration affine history publication packet fem r)
    (selected : packet.qoi = some functional)
    (modeChecks : ∀ m ∈ modes, checkedMode r line m)
    (positive : 0 < (normalizerBand observationPublication terms modes priorWeight (readoutBand r line)).1)
    (solution : ℝ → RealPoint)
    (initial : dist r.input.history.initial.value.real (solution (r.input.history.initial.time : ℝ)) ≤
      (r.input.history.initial.numerical : ℝ))
    (laws : ∀ entry ∈ r.input.history.stages, FollowsConstant r.input.history.model r.registration.slowForcing
      entry.1 solution (r.registration.transferReal (MixedSquareQoI.output functional
        ((problem (source packet)).value (weak_solution_exists (source packet)))))) :
    let density := fun (_ : Component) => readoutDensity r.input.history.maps.1 line solution
    let readout := readoutBand r line
    let z := normalizer terms modes priorWeight density
    E2EObservationReplay.FromOriginal pins protocolBytes contextBytes chronology fossils observationPublication ∧
    GeoLean.Wire.Grammar.ByteDocument affineBytes affine ∧
    checkAffineSources protocol affineDigest readingsDigest affineBytes readings = some () ∧
    E2EAffineLikelihood.reconstruct protocol chronology readings = some (line, modes) ∧
    0 < z ∧
    MassBound (normalizerBand observationPublication terms modes priorWeight readout) z ∧
    (∀ h, Contains (historyProbabilityBand observationPublication terms modes priorWeight readout h)
      (weightedMass ((components terms modes).filter (fun c => c.1 == h)) (fun c => priorWeight c.1)
        (componentMass terms density) / z)) ∧
    (∀ c ∈ components terms modes,
      IntervalIntegrable (fun a => density c a * E2EFossilPosterior.originalCountProduct terms c.1) volume
        (c.2.lower : ℝ) (c.2.upper : ℝ) ∧
      Contains (componentProbabilityBand observationPublication terms modes priorWeight readout c)
        ((priorWeight c.1 : ℝ) * componentMass terms density c / z)) := by
  obtain ⟨sourceBound, _, _, counts⟩ := original_fitted_counts protocolSource contextSource observed fitted
  let density := fun (_ : Component) => readoutDensity r.input.history.maps.1 line solution
  have curves (c : Component) (member : c ∈ components terms modes) :
      IntervalIntegrable (density c) volume (c.2.lower : ℝ) (c.2.upper : ℝ) ∧
      MassBound (readoutBand r line c)
        (∫ age in (c.2.lower : ℝ)..(c.2.upper : ℝ), density c age) := by
    obtain ⟨h, _, chosen⟩ := List.mem_flatMap.mp member
    obtain ⟨m, found, rfl⟩ := List.mem_map.mp chosen
    exact published_mode_readout_sound femChecked checked selected line m solution (modeChecks m found) initial laws
  have posterior := posterior_sound observationPublication terms modes priorWeight density (readoutBand r line)
    (fun _ _ => by simp [priorWeight]) counts curves positive
  exact ⟨sourceBound, affineSource, attachments, decoded, posterior.1.positive_of_lower positive, posterior⟩

#print axioms original_fitted_posterior

end GeoLean.Statistics.E2ERegisteredPosterior
