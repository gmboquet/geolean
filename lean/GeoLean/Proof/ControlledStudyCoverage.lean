import GeoLean.Statistics.SharedStudyCoverage

/-! Scientific coverage rule for the original paired fit. Terminal enclosures
refer to the very trajectories used by the checked posterior. -/
namespace GeoLean.Proof.ControlledStudyCoverage

open GeoLean.Dynamics GeoLean.Statistics
open GeoLean.Statistics.SharedStudyCoverage GeoLean.Statistics.SharedHistoryCoverage
open GeoLean.Dynamics.ForcedSharedAgeSupport.FittedReadouts
open GeoLean.Dynamics.ForcedMultirateHistory (OriginalHistory RealPoint)
open MeasureTheory

def HistoryOrder (fitted : FittedDesign) (names : List String) : Prop :=
  names = [fitted.first, fitted.second]

instance (fitted : FittedDesign) (names : List String) : Decidable (HistoryOrder fitted names) := by
  unfold HistoryOrder
  infer_instance

/-- The posterior weight is computed from the fitted readouts, count rows, and
checked prior. The rule below requires a strictly positive normalizer. -/
noncomputable def posteriorWeight (histories : SharedAgePosteriorPublication.Histories)
    (counts : SharedAgePosteriorPublication.Counts) (prior : List (String × ℚ))
    (readouts : String → ℝ) (name : String) : ℝ :=
  (SharedAgePosteriorPublication.weight prior name : ℝ) *
      SharedAgePosteriorPublication.fittedMass counts readouts name /
    SharedAgePosteriorPublication.normalizer histories counts prior readouts

theorem posteriorWeight_in_row {histories counts prior published readouts table name band}
    (checked : SharedAgePosteriorPublication.PosteriorFor histories counts prior published readouts)
    (positive : published.historyProbabilities = some table) (registered : name ∈ histories.names)
    (row : table.lookup name = some band) :
    0 < SharedAgePosteriorPublication.normalizer histories counts prior readouts ∧
    GeoLean.UQ.CalibratedPosteriorBounds.Contains band (posteriorWeight histories counts prior readouts name) := by
  obtain ⟨normalizer, bounds⟩ := checked.2.2 table positive
  obtain ⟨expected, found, bounded⟩ := bounds name registered
  have same := Option.some.inj (found.symm.trans row)
  exact ⟨normalizer, same ▸ bounded⟩

def TerminalRows (result : Replayed) (left right : ℝ → RealPoint) : Prop :=
  let forward := result.study.forward.forward.projection
  let fit := result.statistics.fitted
  let time := (forward.terminalTime : ℝ)
  (∀ slow fast, (fit.first, slow, fast) ∈ forward.terminals →
    (⟨slow.1, slow.2⟩ : Band).Contains (left time).1 ∧
    (⟨fast.1, fast.2⟩ : Band).Contains (left time).2) ∧
  (∀ slow fast, (fit.second, slow, fast) ∈ forward.terminals →
    (⟨slow.1, slow.2⟩ : Band).Contains (right time).1 ∧
    (⟨fast.1, fast.2⟩ : Band).Contains (right time).2)

def SimultaneousAt (statistics : StatisticalReplay) (forward : E2EForwardPublication.Projection)
    (weight : ℝ) (left right : ℝ → RealPoint)
    (retain : Words statistics.fitted.design → Fin statistics.fitted.design.params.count → Bool) : Prop :=
  let d := statistics.fitted.design
  let time := (forward.terminalTime : ℝ)
  let first := physicalValues (forward.mean : ℝ) (left time).1 (left time).2 1
  let second := physicalValues (forward.mean : ℝ) (right time).1 (right time).2 0
  (statistics.published.coverage : ℝ) ≤ (law d.params.count).real {words | ∀ j,
    (report d (tally d words (retain words)) j).interval.Contains (mix weight (first j) (second j))}

def Simultaneous (result : Replayed) (weight : ℝ) (left right : ℝ → RealPoint)
    (retain : Words result.statistics.fitted.design → Fin result.statistics.fitted.design.params.count → Bool) : Prop :=
  SimultaneousAt result.statistics result.study.forward.forward.projection weight left right retain

/-- Retain the exact decoded trajectories, acquisition roster and shared FEM
quantity on which the inverse theorem already supplies its fitted posterior. -/
def OnOriginalPair (result : Replayed)
    (claim : List ForcedSharedAgeSupport.Group → OriginalHistory → OriginalHistory →
      (ℝ → RealPoint) → (ℝ → RealPoint) → Prop) : Prop :=
  let inputs := result.study.inverse.inputs
  let ctx := inputs.context
  OriginalPairTrajectories ctx.bits ctx.resultBits ctx.base inputs.histories.first.trajectory
    inputs.histories.second.trajectory ctx.registration (some ctx.groups)
    (FEMReservoirSampling.physicalOutput ctx.packet) claim

def FittedPair (result : Replayed) (witnesses : SharedAgeInverseInputs.Witnesses) (prior : List (String × ℚ))
    (retain : Words result.statistics.fitted.design → Fin result.statistics.fitted.design.params.count → Bool) : Prop :=
  let inverse := result.study.inverse
  let histories := inverse.inputs.histories
  let counts := inverse.inputs.counts witnesses
  OnOriginalPair result (fun roster first second left right =>
    let readouts := pairedLikelihood histories.first.name histories.second.name roster first second left right
    let posterior := inverse.result.projection.posterior
    let weight := posteriorWeight histories counts prior readouts result.statistics.fitted.first
    SharedAgePosteriorPublication.PosteriorFor histories counts prior posterior readouts ∧
    0 < SharedAgePosteriorPublication.normalizer histories counts prior readouts ∧
    (TerminalRows result left right → Simultaneous result weight left right retain))

/-- Derive the joint claim for the original fitted pair. Existence of the pair
and positivity of its fitted normalizer follow from the inverse replay. The
remaining physical premise is an enclosure for those same terminal states. -/
theorem registered_pair_coverage {limits bits resultBits pins raw witnesses result}
    (checked : Evidence limits bits resultBits pins raw witnesses result)
    (order : HistoryOrder result.statistics.fitted result.study.inverse.inputs.histories.names)
    (retain : Words result.statistics.fitted.design → Fin result.statistics.fitted.design.params.count → Bool) :
    result.statistics.published = expectedStatistics result.statistics.fitted.design result.statistics.counts ∧
    (19/20 : ℚ) ≤ result.statistics.published.coverage ∧
    ∃ prior, let ctx := result.study.inverse.inputs.context
      likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧ FittedPair result witnesses prior retain := by
  let inverse := result.study.inverse
  let fit := result.statistics.fitted
  have inverseProof := (SharedAgeInverseInputs.replay_sound checked.study.inverse).2.2.2
  obtain ⟨prior, fromOriginal, pair⟩ := inverseProof.posterior.2.2
  refine ⟨checked.statistics.published_exact, checked.statistics.minimum, prior, fromOriginal, ?_⟩
  have named : fit.first ∈ inverse.inputs.histories.names := by
    change inverse.inputs.histories.names = [fit.first, fit.second] at order
    rw [order]
    simp
  obtain ⟨_, _, _, selectedTable, _⟩ := checked.agrees
  refine OriginalPairTrajectories.imp pair ?_
  intro roster first second left right posterior
  let readouts := pairedLikelihood inverse.inputs.histories.first.name inverse.inputs.histories.second.name
    roster first second left right
  have posteriorFor : SharedAgePosteriorPublication.PosteriorFor inverse.inputs.histories
      (inverse.inputs.counts witnesses) prior inverse.result.projection.posterior readouts := posterior
  have selectedRow : (fittedWeights fit).lookup fit.first = some (Band.endpoints fit.design.posterior) := by
    simp [fittedWeights, Band.endpoints]
  have positive := (posteriorWeight_in_row posteriorFor selectedTable named selectedRow).1
  refine ⟨posteriorFor, positive, ?_⟩
  intro terminals
  let weight := posteriorWeight inverse.inputs.histories (inverse.inputs.counts witnesses) prior readouts fit.first
  let time := (result.study.forward.forward.projection.terminalTime : ℝ)
  exact checked.coverage_at_references weight (left time).1 (left time).2 (right time).1 (right time).2
    (fun _ selected _ row => (posteriorWeight_in_row posteriorFor selected named row).2)
    terminals.1 terminals.2 retain

#print axioms posteriorWeight_in_row
#print axioms registered_pair_coverage

end GeoLean.Proof.ControlledStudyCoverage
