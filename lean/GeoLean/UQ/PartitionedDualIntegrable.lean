import GeoLean.UQ.PartitionedDualBound

/-! Every Borel probability law on the compact interval has finite exact moments. -/
namespace GeoLean.UQ.PartitionedDualIntegrable

open GeoLean.UQ.PartitionedDualDomain
open GeoLean.UQ.PartitionedDualBound
open GeoLean.UQ.RobustSource (Quadratic quadraticReal affineReal)
open MeasureTheory Set

private theorem quadratic_continuous (quadratic : Quadratic) : Continuous (quadraticReal quadratic) := by
  unfold quadraticReal
  fun_prop

private theorem pieces_measurable (cells : List Cell) :
    Measurable (fun point : ℝ =>
      ((cells.find? fun cell => decide ((cell.interval.lower : ℝ) ≤ point ∧
        point ≤ (cell.interval.upper : ℝ))).map (fun cell => quadraticReal cell.objective point)).getD 0) := by
  classical
  induction cells with
  | nil => exact measurable_const
  | cons cell rest ih =>
    let chosen : ℝ → ℝ := quadraticReal cell.objective
    let remaining : ℝ → ℝ := fun point =>
      ((rest.find? fun piece => decide ((piece.interval.lower : ℝ) ≤ point ∧
        point ≤ (piece.interval.upper : ℝ))).map (fun piece => quadraticReal piece.objective point)).getD 0
    have region : MeasurableSet cell.region := measurableSet_Icc
    have same : (fun point : ℝ =>
        (((cell :: rest).find? fun piece => decide ((piece.interval.lower : ℝ) ≤ point ∧
          point ≤ (piece.interval.upper : ℝ))).map (fun piece => quadraticReal piece.objective point)).getD 0) =
        cell.region.piecewise chosen remaining := by
      funext point
      by_cases inside : point ∈ cell.region
      · have exact : (cell.interval.lower : ℝ) ≤ point ∧ point ≤ (cell.interval.upper : ℝ) := inside
        simp [exact, Set.piecewise, inside, chosen]
      · have exact : ¬ ((cell.interval.lower : ℝ) ≤ point ∧ point ≤ (cell.interval.upper : ℝ)) := inside
        simp [exact, Set.piecewise, inside, remaining]
    rw [same]
    exact Measurable.piecewise region (quadratic_continuous cell.objective).measurable ih

theorem objective_measurable (partition : Partition) : Measurable (objective partition) :=
  (pieces_measurable partition.cells).comp measurable_subtype_coe

private theorem piecewise_norm_bound (cells : List Cell) (domain : Set ℝ) (compact : IsCompact domain) :
    ∃ bound : ℝ, 0 ≤ bound ∧
      ∀ cell ∈ cells, ∀ point ∈ domain, ‖quadraticReal cell.objective point‖ ≤ bound := by
  induction cells with
  | nil => exact ⟨0, le_rfl, by simp⟩
  | cons cell rest ih =>
    obtain ⟨headBound, headLe⟩ := compact.exists_bound_of_continuousOn (quadratic_continuous cell.objective).continuousOn
    obtain ⟨tailBound, nonnegative, tailLe⟩ := ih
    refine ⟨max headBound tailBound, nonnegative.trans (le_max_right _ _), ?_⟩
    intro piece present point inside
    rcases List.mem_cons.mp present with rfl | later
    · exact (headLe point inside).trans (le_max_left _ _)
    · exact (tailLe piece later point inside).trans (le_max_right _ _)

theorem objective_integrable (partition : Partition) (law : Measure (Parameters partition))
    [IsFiniteMeasure law] : Integrable (objective partition) law := by
  obtain ⟨bound, nonnegative, bounded⟩ :=
    piecewise_norm_bound partition.cells (Icc (partition.domain.lower : ℝ) (partition.domain.upper : ℝ)) isCompact_Icc
  refine Integrable.of_bound (objective_measurable partition).aestronglyMeasurable bound
    (Filter.Eventually.of_forall fun point => ?_)
  cases selected : realCell partition point.val with
  | none => simpa [objective, selected] using nonnegative
  | some cell =>
    have retained := (realCell_valid selected).1
    simpa [objective, selected] using bounded cell retained point.val point.property

theorem moment_integrable (profile : Profile) (law : Measure (Parameters profile.partition))
    [IsFiniteMeasure law] : Integrable (fun point => affineReal profile.moment point.val) law := by
  have continuous : Continuous (affineReal profile.moment) := by
    unfold affineReal
    fun_prop
  obtain ⟨bound, bounded⟩ := (isCompact_Icc (a := (profile.partition.domain.lower : ℝ))
    (b := (profile.partition.domain.upper : ℝ))).exists_bound_of_continuousOn continuous.continuousOn
  exact Integrable.of_bound (continuous.measurable.comp measurable_subtype_coe).aestronglyMeasurable bound
    (Filter.Eventually.of_forall fun point => bounded point.val point.property)

def AllMomentLawsUpper (profile : Profile) (upper : ℝ) : Prop :=
  ∀ (law : Measure (Parameters profile.partition)) [IsProbabilityMeasure law],
    (∫ x, affineReal profile.moment x.val ∂law) = (profile.target : ℝ) →
    (∫ x, objective profile.partition x ∂law) ≤ upper

theorem all_moment_laws {profile : Profile} {upper : ℝ} (bounded : profile.GlobalUpper upper) :
    AllMomentLawsUpper profile upper := by
  intro law probability moment
  exact bounded law (objective_integrable profile.partition law) (moment_integrable profile law) moment

#print axioms objective_measurable
#print axioms objective_integrable
#print axioms moment_integrable
#print axioms all_moment_laws

end GeoLean.UQ.PartitionedDualIntegrable
