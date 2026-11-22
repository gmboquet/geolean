import GeoLean.Statistics.JointProxyInference
import GeoLean.Statistics.DependentRiskSource

/-! Shared source-keyed chronology, errors and inference on one declared law. -/
namespace GeoLean.Statistics.JointProxyInference

open GeoLean.General (SourceIndex)
open MeasureTheory

structure Row where
  product : Product
  transferOriginal : SourceIndex
  observationOriginal : SourceIndex
  instrument : SourceIndex
  transfer : Transfer
  reading : Reading
  failureOriginals : List SourceIndex
  deriving DecidableEq

def Row.projection (row : Row) : Projection := row.transfer.project row.reading

def Row.informative (row : Row) : Bool :=
  row.reading.informative && match row.projection with
    | .empty => false
    | .closed _ => true

structure Declaration where
  roster : Roster
  rows : List Row
  risk : DependentRiskSource.Declaration
  deriving DecidableEq

def Declaration.informativeUnits (selected : Declaration) : List SourceIndex :=
  ((selected.rows.filter Row.informative).map (fun row => row.product.unit)).dedup

def Declaration.Valid (selected : Declaration) : Prop :=
  selected.roster.Valid ∧ selected.rows.map Row.product = selected.roster.protectedProducts ∧
    (∀ row ∈ selected.rows, row.transfer.Valid ∧ row.reading.Valid) ∧
    selected.risk.law = selected.roster.originals.law ∧
    selected.risk.uses = selected.rows.flatMap Row.failureOriginals ∧ selected.risk.Valid

instance (selected : Declaration) : Decidable selected.Valid := by
  unfold Declaration.Valid
  infer_instance

structure SharedWorld (Ω : Type*) where
  chronology : SourceIndex → Ω → ℝ
  calibration : SourceIndex → Ω → ℝ
  forcing : SourceIndex → Ω → ℝ
  ancestry : SourceIndex → Ω → ℝ
  instrument : SourceIndex → Ω → ℝ
  rawObservation : SourceIndex → Ω → ℝ

def SharedWorld.age {Ω : Type*} (world : SharedWorld Ω) (row : Row) (ω : Ω) : ℝ :=
  world.chronology row.product.lineage.chronology ω

def SharedWorld.signal {Ω : Type*} (world : SharedWorld Ω) (row : Row) (ω : Ω) : ℝ :=
  row.transfer.signal (world.age row ω)

theorem SharedWorld.shared_chronology {Ω : Type*} (world : SharedWorld Ω) {first second : Row}
    (same : first.product.lineage.chronology = second.product.lineage.chronology) (ω : Ω) :
    world.age first ω = world.age second ω :=
  congrArg (fun original => world.chronology original ω) same

structure SharedWorld.Admitted {Ω : Type*} (world : SharedWorld Ω) (row : Row) (ω : Ω) : Prop where
  dated : row.transfer.window.Contains (world.age row ω)
  observed : row.reading.Contains (world.rawObservation row.observationOriginal ω)
  calibration : |world.calibration row.product.lineage.calibration ω| ≤ (row.transfer.calibrationError : ℝ)
  forcing : |world.forcing row.product.lineage.forcing ω| ≤ (row.transfer.forcingError : ℝ)
  ancestry : |world.ancestry row.product.lineage.modelAncestry ω| ≤ (row.transfer.ancestryError : ℝ)
  instrument : |world.instrument row.instrument ω| ≤ (row.transfer.instrumentError : ℝ)
  observation : world.rawObservation row.observationOriginal ω =
    world.signal row ω + world.calibration row.product.lineage.calibration ω +
      world.forcing row.product.lineage.forcing ω + world.ancestry row.product.lineage.modelAncestry ω +
      world.instrument row.instrument ω

theorem SharedWorld.Admitted.signal_enclosed {Ω : Type*} {world : SharedWorld Ω} {row : Row} {ω : Ω}
    (admitted : world.Admitted row ω) : row.projection.Contains (world.signal row ω) := by
  have calibration := abs_le.mp admitted.calibration
  have forcing := abs_le.mp admitted.forcing
  have ancestry := abs_le.mp admitted.ancestry
  have instrument := abs_le.mp admitted.instrument
  have total_error : |world.rawObservation row.observationOriginal ω - world.signal row ω| ≤
      (row.transfer.radius : ℝ) := by
    apply abs_le.mpr
    simp only [Transfer.radius, Rat.cast_add]
    constructor <;> linarith [admitted.observation, calibration.1, calibration.2, forcing.1, forcing.2,
      ancestry.1, ancestry.2, instrument.1, instrument.2]
  exact Transfer.project_sound admitted.dated admitted.observed total_error

structure Interpretation (Ω : Type*) [MeasurableSpace Ω] (selected : Declaration) where
  exactOriginals : Scope
  original_scope : exactOriginals = selected.roster.originals
  jointRisk : DependentRiskSource.Interpretation (Ω := Ω) selected.risk
  world : SharedWorld Ω
  row_admissible : ∀ row ∈ selected.rows, ∀ ω,
    ω ∉ DependentRiskSource.eventUnion jointRisk.event row.failureOriginals → world.Admitted row ω

theorem Interpretation.all_rows_enclosed {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (valid : selected.Valid) {ω : Ω}
    (outside : ω ∉ DependentRiskSource.eventUnion meaning.jointRisk.event selected.risk.uses) :
    ∀ row ∈ selected.rows, row.projection.Contains (meaning.world.signal row ω) := by
  intro row registered
  apply (meaning.row_admissible row registered ω ?_).signal_enclosed
  intro localFailure
  obtain ⟨original, local_use, event⟩ := localFailure
  exact outside ⟨original, by rw [valid.2.2.2.2.1]; exact List.mem_flatMap.mpr ⟨row, registered, local_use⟩, event⟩

structure SelectedUse (selected : Declaration) where
  use : Use
  enrolled_use : use ∈ selected.roster.uses
  row : Row
  enrolled_row : row ∈ selected.rows
  same_product : use.product = row.product.original

def Interpretation.issuedFailure {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (choose : Ω → Option (SelectedUse selected)) : Set Ω :=
  {ω | ∃ issued, choose ω = some issued ∧ ¬ issued.row.projection.Contains (meaning.world.signal issued.row ω)}

theorem Interpretation.issued_bound {Ω : Type*} [MeasurableSpace Ω] {selected : Declaration}
    (meaning : Interpretation Ω selected) (valid : selected.Valid) (choose : Ω → Option (SelectedUse selected)) :
    Risk.Bound meaning.jointRisk.law (meaning.issuedFailure choose) (selected.risk.total : ℝ) := by
  letI := meaning.jointRisk.probability
  have included : meaning.issuedFailure choose ⊆ DependentRiskSource.eventUnion meaning.jointRisk.event selected.risk.uses := by
    intro ω ⟨issued, _, misses⟩
    by_contra outside
    exact misses (meaning.all_rows_enclosed valid outside issued.row issued.enrolled_row)
  exact ⟨(measureReal_mono included).trans
    (selected.risk.dependent_union valid.2.2.2.2.2 meaning.jointRisk).bound⟩

#print axioms SharedWorld.shared_chronology
#print axioms SharedWorld.Admitted.signal_enclosed
#print axioms Interpretation.all_rows_enclosed
#print axioms Interpretation.issued_bound

end GeoLean.Statistics.JointProxyInference
