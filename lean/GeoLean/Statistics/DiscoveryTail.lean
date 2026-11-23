import GeoLean.Statistics.DiscoverySignificance
import GeoLean.Statistics.DependentRiskSource

/-! Exact registered tails under every admitted nuisance law. -/
namespace GeoLean.Statistics.DiscoverySignificance

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.JointProxyInference (Band)
open MeasureTheory

def TailDirection.Crosses (direction : TailDirection) (threshold value : ℝ) : Prop :=
  match direction with
  | .upper => threshold ≤ value
  | .lower => value ≤ threshold
  | .twoSided => threshold ≤ |value|

def Row.Computed (row : Row) : Prop :=
  match row.disposition with
  | .computed .. => True
  | .unavailable _ => False

instance (row : Row) : Decidable row.Computed := by
  unfold Row.Computed
  split <;> infer_instance

structure TailEstimate where
  row : Row
  computation : SourceIndex
  estimatedProbability : ℚ
  numericError : ℚ
  deriving DecidableEq

def probabilityBand (estimate error : ℚ) : Band :=
  ⟨max 0 (estimate - error), min 1 (estimate + error)⟩

theorem probability_band_encloses {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    [IsProbabilityMeasure law] (event : Set Ω) (estimate error : ℚ)
    (enclosed : |law.real event - (estimate : ℝ)| ≤ (error : ℝ)) :
    (probabilityBand estimate error).Contains (law.real event) := by
  obtain ⟨lower, upper⟩ := abs_le.mp enclosed
  simp only [Band.Contains, probabilityBand, Rat.cast_max, Rat.cast_min, Rat.cast_zero, Rat.cast_one,
    Rat.cast_sub, Rat.cast_add]
  exact ⟨max_le measureReal_nonneg (by linarith), le_min measureReal_le_one (by linarith)⟩

def TailEstimate.band (estimate : TailEstimate) : Band :=
  probabilityBand estimate.estimatedProbability estimate.numericError

theorem TailEstimate.encloses {Ω : Type*} [MeasurableSpace Ω] (law : Measure Ω)
    [IsProbabilityMeasure law] (event : Set Ω) (estimate : TailEstimate)
    (error : |law.real event - (estimate.estimatedProbability : ℝ)| ≤ (estimate.numericError : ℝ)) :
    estimate.band.Contains (law.real event) :=
  probability_band_encloses law event estimate.estimatedProbability estimate.numericError error

structure TailReport (request : Declaration) (run : Run) where
  valid_request : request.Valid
  valid_run : run.Valid request
  estimates : List TailEstimate
  exact_rows : estimates.map TailEstimate.row = run.rows
  complete : ∀ estimate ∈ estimates, estimate.row.Computed
  valid_numeric : ∀ estimate ∈ estimates, 0 ≤ estimate.numericError ∧ estimate.band.Ordered
  allocation : DependentRiskSource.Declaration
  allocation_valid : allocation.Valid
  dependence_exact : allocation.law = request.originals.dependence
  exact_events : allocation.uses = request.selectedCells.map Cell.event

def TailReport.globalUpper {request : Declaration} {run : Run} (report : TailReport request run) : ℚ :=
  min 1 report.allocation.total

variable {request : Declaration} {run : Run}

theorem TailReport.estimated_cell_is_selected (report : TailReport request run)
    {estimate : TailEstimate} (included : estimate ∈ report.estimates) : estimate.row.cell ∈ request.selectedCells := by
  have row : estimate.row ∈ run.rows := by
    rw [← report.exact_rows]
    exact List.mem_map.mpr ⟨estimate, included, rfl⟩
  rw [← report.valid_run.2.2.1]
  exact List.mem_map.mpr ⟨estimate.row, row, rfl⟩

theorem TailReport.same_event_receives_one_ticket (report : TailReport request run) :
    report.allocation.events.Nodup ∧ ∀ cell ∈ request.selectedCells, cell.event ∈ report.allocation.events := by
  have charged := DependentRiskSource.Declaration.charged_once report.allocation_valid
  refine ⟨charged.1, ?_⟩
  intro cell selected
  apply charged.2
  rw [report.exact_events]
  exact List.mem_map.mpr ⟨cell, selected, rfl⟩

structure NullMeaning (Nuisance Ω : Type*) [MeasurableSpace Ω] (report : TailReport request run) where
  nullOriginal : SourceIndex
  null_exact : nullOriginal = request.originals.nullHypothesis
  nuisanceOriginal : SourceIndex
  nuisance_exact : nuisanceOriginal = request.originals.nuisanceClass
  statisticOriginal : SourceIndex
  statistic_exact : statisticOriginal = request.originals.statistic
  calibrationOriginal : SourceIndex
  calibration_exact : calibrationOriginal = request.originals.calibration
  nuisances : Set Nuisance
  nonempty : nuisances.Nonempty
  hypothesisLaw : nuisances → DependentRiskSource.Interpretation (Ω := Ω) report.allocation
  statistic : Cell → nuisances → Ω → ℝ
  event_exact : ∀ nuisance : nuisances, ∀ cell ∈ request.selectedCells,
    (hypothesisLaw nuisance).event cell.event =
      {world | cell.direction.Crosses (cell.threshold : ℝ) (statistic cell nuisance world)}
  numeric_exact : ∀ estimate ∈ report.estimates, ∀ nuisance : nuisances,
    |(hypothesisLaw nuisance).law.real ((hypothesisLaw nuisance).event estimate.row.cell.event) -
      (estimate.estimatedProbability : ℝ)| ≤ (estimate.numericError : ℝ)

variable {Nuisance Ω : Type*} [MeasurableSpace Ω] {report : TailReport request run}

theorem NullMeaning.local_exceedance_enclosed (meaning : NullMeaning Nuisance Ω report)
    {original : SourceIndex} (selected : request.scope = .local original)
    {estimate : TailEstimate} (included : estimate ∈ report.estimates) (nuisance : meaning.nuisances) :
    estimate.row.cell.original = original ∧
      estimate.band.Contains ((meaning.hypothesisLaw nuisance).law.real
        {world | estimate.row.cell.direction.Crosses (estimate.row.cell.threshold : ℝ)
          (meaning.statistic estimate.row.cell nuisance world)}) := by
  have retained := report.estimated_cell_is_selected included
  letI := (meaning.hypothesisLaw nuisance).probability
  refine ⟨(request.selected_local_cell_is_enrolled selected retained).2, ?_⟩
  rw [← meaning.event_exact nuisance estimate.row.cell retained]
  exact estimate.encloses (meaning.hypothesisLaw nuisance).law
    ((meaning.hypothesisLaw nuisance).event estimate.row.cell.event) (meaning.numeric_exact estimate included nuisance)

theorem NullMeaning.exact_selected_union (meaning : NullMeaning Nuisance Ω report) (nuisance : meaning.nuisances) :
    DependentRiskSource.eventUnion (meaning.hypothesisLaw nuisance).event report.allocation.uses =
      {world | ∃ cell ∈ request.selectedCells,
        cell.direction.Crosses (cell.threshold : ℝ) (meaning.statistic cell nuisance world)} := by
  rw [report.exact_events]
  ext world
  constructor
  · rintro ⟨event, recorded, crosses⟩
    obtain ⟨cell, kept, rfl⟩ := List.mem_map.mp recorded
    rw [meaning.event_exact nuisance cell kept] at crosses
    exact ⟨cell, kept, crosses⟩
  · rintro ⟨cell, kept, crosses⟩
    refine ⟨cell.event, List.mem_map.mpr ⟨cell, kept, rfl⟩, ?_⟩
    rw [meaning.event_exact nuisance cell kept]
    exact crosses

theorem NullMeaning.global_exceedance_bound (meaning : NullMeaning Nuisance Ω report)
    (global : request.scope = .global) (nuisance : meaning.nuisances) :
    Risk.Bound (meaning.hypothesisLaw nuisance).law
      {world | ∃ cell ∈ request.cells,
        cell.direction.Crosses (cell.threshold : ℝ) (meaning.statistic cell nuisance world)}
      (report.globalUpper : ℝ) := by
  letI := (meaning.hypothesisLaw nuisance).probability
  have bound := (DependentRiskSource.Declaration.dependent_union report.allocation_valid
    (meaning.hypothesisLaw nuisance)).bound
  rw [meaning.exact_selected_union nuisance] at bound
  have allCells : request.selectedCells = request.cells := by simp [Declaration.selectedCells, global]
  rw [allCells] at bound
  refine ⟨?_⟩
  simp only [TailReport.globalUpper, Rat.cast_min, Rat.cast_one]
  exact le_min measureReal_le_one bound

#print axioms TailEstimate.encloses
#print axioms TailReport.same_event_receives_one_ticket
#print axioms NullMeaning.local_exceedance_enclosed
#print axioms NullMeaning.exact_selected_union
#print axioms NullMeaning.global_exceedance_bound

end GeoLean.Statistics.DiscoverySignificance
