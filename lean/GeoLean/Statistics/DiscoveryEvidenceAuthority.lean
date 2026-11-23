import GeoLean.Statistics.DiscoveryTail

/-! Anticipated detection, observed significance and acquisition are distinct evidence. -/
namespace GeoLean.Statistics.DiscoverySignificance

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.JointProxyInference (Band)
open MeasureTheory

variable {request : Declaration} {run : Run}

structure ExpectedPerformance (Ω : Type*) [MeasurableSpace Ω] (request : Declaration) (run : Run) where
  design : SourceIndex
  simulator : SourceIndex
  alternativeLaw : SourceIndex
  exact_mode : request.mode = .expected design simulator alternativeLaw
  valid_run : run.Valid request
  computation : SourceIndex
  law : Measure Ω
  probability : IsProbabilityMeasure law
  statistic : Cell → Ω → ℝ
  estimate : ℚ
  numericError : ℚ
  error : |law.real {world | ∃ cell ∈ request.selectedCells,
    cell.direction.Crosses (cell.threshold : ℝ) (statistic cell world)} - (estimate : ℝ)| ≤ (numericError : ℝ)

def ExpectedPerformance.detects {Ω : Type*} [MeasurableSpace Ω]
    (expected : ExpectedPerformance Ω request run) : Set Ω :=
  {world | ∃ cell ∈ request.selectedCells,
    cell.direction.Crosses (cell.threshold : ℝ) (expected.statistic cell world)}

theorem ExpectedPerformance.anticipated_detection {Ω : Type*} [MeasurableSpace Ω]
    (expected : ExpectedPerformance Ω request run) :
    (probabilityBand expected.estimate expected.numericError).Contains (expected.law.real expected.detects) := by
  letI := expected.probability
  exact probability_band_encloses expected.law expected.detects _ _ expected.error

/-- These roles identify an independently reviewed acquisition claim.
Authentication and the acquisition correspondence are supplied by the host. -/
structure AcquisitionWitness (measurement acquisition release : SourceIndex) where
  collector : SourceIndex
  analysisOperator : SourceIndex
  reviewer : SourceIndex
  collector_ne_analysis : collector ≠ analysisOperator
  reviewer_ne_collector : reviewer ≠ collector
  reviewer_ne_analysis : reviewer ≠ analysisOperator
  custodyOriginal : SourceIndex
  reviewOriginal : SourceIndex
  measuredOriginal : SourceIndex
  acquisitionOriginal : SourceIndex
  releaseOriginal : SourceIndex
  measured_exact : measuredOriginal = measurement
  acquisition_exact : acquisitionOriginal = acquisition
  release_exact : releaseOriginal = release

inductive ObservationOrigin (measurement acquisition release : SourceIndex) where
  | publishedModelReplay (archive : SourceIndex)
  | independentlyAcquired (witness : AcquisitionWitness measurement acquisition release)

inductive ObservationAuthority where
  | analyticalArchive
  | reviewedAcquisition
  deriving DecidableEq, Repr

def ObservationOrigin.authority {measurement acquisition release : SourceIndex} :
    ObservationOrigin measurement acquisition release → ObservationAuthority
  | .publishedModelReplay _ => .analyticalArchive
  | .independentlyAcquired _ => .reviewedAcquisition

theorem ObservationOrigin.acquisition_authority_has_its_own_witness {measurement acquisition release : SourceIndex}
    (origin : ObservationOrigin measurement acquisition release)
    (reviewed : origin.authority = .reviewedAcquisition) :
    ∃ witness : AcquisitionWitness measurement acquisition release, origin = .independentlyAcquired witness := by
  cases origin with
  | publishedModelReplay archive => cases reviewed
  | independentlyAcquired witness => exact ⟨witness, rfl⟩

structure ObservedEvidence (request : Declaration) (run : Run) where
  measurement : SourceIndex
  acquisition : SourceIndex
  release : SourceIndex
  releasedAt : ℕ
  exact_mode : request.mode = .observed measurement acquisition release releasedAt
  valid_run : run.Valid request
  analysis : SourceIndex
  origin : ObservationOrigin measurement acquisition release

theorem ExpectedPerformance.cannot_substitute_observed {Ω : Type*} [MeasurableSpace Ω]
    (expected : ExpectedPerformance Ω request run) (observed : ObservedEvidence request run) : False := by
  have same := expected.exact_mode.symm.trans observed.exact_mode
  cases same

def TailDirection.CrossesRat (direction : TailDirection) (threshold value : ℚ) : Prop :=
  match direction with
  | .upper => threshold ≤ value
  | .lower => value ≤ threshold
  | .twoSided => threshold ≤ |value|

instance (direction : TailDirection) (threshold value : ℚ) : Decidable (direction.CrossesRat threshold value) := by
  cases direction <;> unfold TailDirection.CrossesRat <;> infer_instance

def Row.Crossed (row : Row) : Prop :=
  match row.disposition with
  | .computed _ value => row.cell.direction.CrossesRat row.cell.threshold value
  | .unavailable _ => False

instance (row : Row) : Decidable row.Crossed := by
  unfold Row.Crossed
  split <;> infer_instance

inductive ObservedSignificance (observed : ObservedEvidence request run) (report : TailReport request run) where
  | singleCell (original : SourceIndex) (scope : request.scope = .local original)
      (estimate : TailEstimate) (retained : estimate ∈ report.estimates)
      (crossed : estimate.row.Crossed) (level : estimate.band.upper ≤ request.alpha)
  | fullSearch (scope : request.scope = .global)
      (crossed : ∃ row ∈ run.rows, row.Crossed) (level : report.globalUpper ≤ request.alpha)

variable {observed : ObservedEvidence request run} {report : TailReport request run}
variable {Nuisance Ω : Type*} [MeasurableSpace Ω]

def ObservedSignificance.referenceEvent (claim : ObservedSignificance observed report)
    (meaning : NullMeaning Nuisance Ω report) (nuisance : meaning.nuisances) : Set Ω :=
  match claim with
  | .singleCell _ _ estimate _ _ _ =>
    {world | estimate.row.cell.direction.Crosses (estimate.row.cell.threshold : ℝ)
      (meaning.statistic estimate.row.cell nuisance world)}
  | .fullSearch .. =>
    {world | ∃ cell ∈ request.cells,
      cell.direction.Crosses (cell.threshold : ℝ) (meaning.statistic cell nuisance world)}

theorem ObservedSignificance.conditional_null_bound (claim : ObservedSignificance observed report)
    (meaning : NullMeaning Nuisance Ω report) (nuisance : meaning.nuisances) :
    Risk.Bound (meaning.hypothesisLaw nuisance).law (claim.referenceEvent meaning nuisance) (request.alpha : ℝ) := by
  cases claim with
  | singleCell original scope estimate retained crossed level =>
    have enclosure := (meaning.local_exceedance_enclosed scope retained nuisance).2
    exact ⟨enclosure.2.trans (by exact_mod_cast level)⟩
  | fullSearch scope crossed level =>
    exact ⟨(meaning.global_exceedance_bound scope nuisance).bound.trans (by exact_mod_cast level)⟩

#print axioms ExpectedPerformance.anticipated_detection
#print axioms ObservationOrigin.acquisition_authority_has_its_own_witness
#print axioms ExpectedPerformance.cannot_substitute_observed
#print axioms ObservedSignificance.conditional_null_bound

end GeoLean.Statistics.DiscoverySignificance
