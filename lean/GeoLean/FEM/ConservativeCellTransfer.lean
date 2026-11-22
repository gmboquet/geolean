import GeoLean.Analysis
import GeoLean.General.ScientificTypes
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace GeoLean.FEM.ConservativeCellTransfer
open GeoLean.General
open MeasureTheory
open scoped BigOperators

structure Weights (Source Destination : Type*) where
  sourceVolume : Source → ℚ
  destinationVolume : Destination → ℚ
  overlap : Destination → Source → ℚ

variable {Source Destination : Type*} [Fintype Source] [Fintype Destination]

structure Balanced (weights : Weights Source Destination) : Prop where
  source_positive : ∀ cell, 0 < weights.sourceVolume cell
  destination_positive : ∀ cell, 0 < weights.destinationVolume cell
  overlap_nonnegative : ∀ receiver donor, 0 ≤ weights.overlap receiver donor
  source_partition : ∀ donor, (∑ receiver, weights.overlap receiver donor) = weights.sourceVolume donor
  destination_partition : ∀ receiver, (∑ donor, weights.overlap receiver donor) = weights.destinationVolume receiver

instance (weights : Weights Source Destination) : Decidable (Balanced weights) :=
  decidable_of_iff
    ((∀ donor, 0 < weights.sourceVolume donor) ∧
      (∀ receiver, 0 < weights.destinationVolume receiver) ∧
      (∀ receiver donor, 0 ≤ weights.overlap receiver donor) ∧
      (∀ donor, (∑ receiver, weights.overlap receiver donor) = weights.sourceVolume donor) ∧
      (∀ receiver, (∑ donor, weights.overlap receiver donor) = weights.destinationVolume receiver))
    ⟨fun ⟨source, destination, overlap, columns, rows⟩ => ⟨source, destination, overlap, columns, rows⟩,
      fun facts => ⟨facts.source_positive, facts.destination_positive, facts.overlap_nonnegative,
        facts.source_partition, facts.destination_partition⟩⟩

/-- Transfer a piecewise constant donor field to an average on each receiver cell. -/
def Weights.remap (weights : Weights Source Destination) (field : Source → ℚ) (receiver : Destination) : ℚ :=
  (∑ donor, weights.overlap receiver donor * field donor) / weights.destinationVolume receiver

theorem Weights.remap_conserves_integral (weights : Weights Source Destination) (balanced : Balanced weights)
    (field : Source → ℚ) :
    (∑ receiver, weights.destinationVolume receiver * weights.remap field receiver) =
      ∑ donor, weights.sourceVolume donor * field donor := by
  calc
    _ = ∑ receiver, ∑ donor, weights.overlap receiver donor * field donor := by
      apply Finset.sum_congr rfl
      intro receiver _
      rw [remap, mul_comm (weights.destinationVolume receiver), div_mul_cancel₀ _ (balanced.destination_positive receiver).ne']
    _ = ∑ donor, ∑ receiver, weights.overlap receiver donor * field donor := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro donor _
      rw [← Finset.sum_mul, balanced.source_partition]

theorem Weights.remap_nonnegative (weights : Weights Source Destination) (balanced : Balanced weights)
    (field : Source → ℚ) (nonnegative : ∀ donor, 0 ≤ field donor) (receiver : Destination) :
    0 ≤ weights.remap field receiver :=
  div_nonneg (Finset.sum_nonneg fun donor _ => mul_nonneg
    (balanced.overlap_nonnegative receiver donor) (nonnegative donor))
    (balanced.destination_positive receiver).le

/-- A receiver's local error uses bounds for the actual positively overlapping donors. -/
theorem Weights.remap_local_error (weights : Weights Source Destination) (balanced : Balanced weights)
    (field : Source → ℚ) (receiver : Destination) (target radius : ℚ)
    (localBounds : ∀ donor, 0 < weights.overlap receiver donor → |field donor - target| ≤ radius) :
    |weights.remap field receiver - target| ≤ radius := by
  have positive := balanced.destination_positive receiver
  have difference : weights.remap field receiver - target =
      (∑ donor, weights.overlap receiver donor * (field donor - target)) / weights.destinationVolume receiver := by
    apply (eq_div_iff positive.ne').mpr
    rw [remap, sub_mul, div_mul_cancel₀ _ positive.ne']
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, balanced.destination_partition, mul_comm target]
  rw [difference, abs_div, abs_of_pos positive]
  apply (div_le_iff₀ positive).mpr
  calc
    _ ≤ ∑ donor, |weights.overlap receiver donor * (field donor - target)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ donor, weights.overlap receiver donor * radius := by
      apply Finset.sum_le_sum
      intro donor _
      have nonnegative := balanced.overlap_nonnegative receiver donor
      rw [abs_mul, abs_of_nonneg nonnegative]
      by_cases overlaps : 0 < weights.overlap receiver donor
      · exact mul_le_mul_of_nonneg_left (localBounds donor overlaps) nonnegative
      · have absent := le_antisymm (le_of_not_gt overlaps) nonnegative
        simp [absent]
    _ = _ := by rw [← Finset.sum_mul, balanced.destination_partition, mul_comm]

structure Interval where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Interval.domain (interval : Interval) : Set ℝ :=
  Set.Ico (interval.lower : ℝ) (interval.upper : ℝ)

def Interval.width (interval : Interval) : ℚ := interval.upper - interval.lower

def Interval.overlapWidth (receiver donor : Interval) : ℚ :=
  max (min receiver.upper donor.upper - max receiver.lower donor.lower) 0

theorem Interval.width_is_measure (interval : Interval) (ordered : interval.lower ≤ interval.upper) :
    volume.real interval.domain = (interval.width : ℝ) := by
  rw [domain, Real.volume_real_Ico_of_le (by exact_mod_cast ordered), width, Rat.cast_sub]

theorem Interval.overlap_is_measure (receiver donor : Interval) :
    volume.real (receiver.domain ∩ donor.domain) = (receiver.overlapWidth donor : ℝ) := by
  simp only [domain, Set.Ico_inter_Ico, Real.volume_real_Ico,
    overlapWidth, Rat.cast_sub, Rat.cast_min, Rat.cast_max, Rat.cast_zero]

def intervalWeights (source : Source → Interval) (destination : Destination → Interval) :
    Weights Source Destination where
  sourceVolume donor := (source donor).width
  destinationVolume receiver := (destination receiver).width
  overlap receiver donor := (destination receiver).overlapWidth (source donor)

structure Grid where
  original : SourceIndex
  cells : List Interval
  deriving DecidableEq

def Grid.cell (grid : Grid) (index : Fin grid.cells.length) : Interval := grid.cells[index.val]

def Grid.Ordered (grid : Grid) : Prop :=
  0 < grid.cells.length ∧ grid.cells.Pairwise (fun left right => left.upper ≤ right.lower)

instance (grid : Grid) : Decidable grid.Ordered := by
  unfold Grid.Ordered
  infer_instance

structure Selection where
  context : SourceIndex
  donor : Grid
  receiver : Grid
  originalField : SourceIndex
  values : List ℚ
  deriving DecidableEq

def Selection.weights (selected : Selection) :
    Weights (Fin selected.donor.cells.length) (Fin selected.receiver.cells.length) :=
  intervalWeights selected.donor.cell selected.receiver.cell

def Selection.Valid (selected : Selection) : Prop :=
  selected.donor.Ordered ∧ selected.receiver.Ordered ∧
    selected.values.length = selected.donor.cells.length ∧ Balanced selected.weights

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

structure CheckedTransfer (selected submitted : Selection) : Type where
  original : submitted = selected
  valid : selected.Valid

def CheckedTransfer.check (selected submitted : Selection) : Option (CheckedTransfer selected submitted) :=
  if exact : submitted = selected ∧ selected.Valid then some ⟨exact.1, exact.2⟩ else none

theorem CheckedTransfer.check_accepts {selected submitted} :
    (check selected submitted).isSome = true ↔ submitted = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

def CheckedTransfer.donorValue {selected submitted : Selection} (checked : CheckedTransfer selected submitted)
    (index : Fin selected.donor.cells.length) : ℚ :=
  selected.values[index.val]'(by rw [checked.valid.2.2.1]; exact index.isLt)

def CheckedTransfer.remap {selected submitted : Selection} (checked : CheckedTransfer selected submitted)
    (receiver : Fin selected.receiver.cells.length) : ℚ :=
  selected.weights.remap checked.donorValue receiver

def CheckedTransfer.matchesReceiver {selected submitted : Selection} (checked : CheckedTransfer selected submitted)
    (reported : List ℚ) : Bool :=
  decide (reported = List.ofFn checked.remap)

theorem CheckedTransfer.matchesReceiver_exact {selected submitted : Selection}
    (checked : CheckedTransfer selected submitted) (reported : List ℚ) :
    checked.matchesReceiver reported = true ↔ reported = List.ofFn checked.remap := by
  simp [matchesReceiver]

theorem Grid.disjoint_domains (grid : Grid) (ordered : grid.Ordered) :
    Pairwise (fun first second : Fin grid.cells.length =>
      Disjoint (grid.cell first).domain (grid.cell second).domain) := by
  have orderedPair {first second : Fin grid.cells.length} (before : first < second) :
      Disjoint (grid.cell first).domain (grid.cell second).domain := by
    have orderedEndpoints : (grid.cell first).upper ≤ (grid.cell second).lower :=
      List.pairwise_iff_get.mp ordered.2 first second before
    have orderedReal : ((grid.cell first).upper : ℝ) ≤ ((grid.cell second).lower : ℝ) := by
      exact_mod_cast orderedEndpoints
    apply Set.disjoint_left.mpr
    intro point firstMember secondMember
    exact (not_lt_of_ge (orderedReal.trans secondMember.1)) firstMember.2
  intro first second distinct
  exact (lt_or_gt_of_ne distinct).elim orderedPair (fun before => (orderedPair before).symm)

noncomputable def Grid.piecewiseConstant (grid : Grid) (values : Fin grid.cells.length → ℝ) (point : ℝ) : ℝ :=
  ∑ cell, (grid.cell cell).domain.indicator (fun _ => values cell) point

private theorem Grid.integral_piecewiseConstant_under (grid : Grid) (values : Fin grid.cells.length → ℝ)
    (measure : Measure ℝ) (finite : ∀ cell, measure (grid.cell cell).domain ≠ ⊤) :
    (∫ point, grid.piecewiseConstant values point ∂measure) =
      ∑ cell, measure.real (grid.cell cell).domain * values cell := by
  have integrable (cell : Fin grid.cells.length) :
      Integrable ((grid.cell cell).domain.indicator (fun _ => values cell)) measure := by
    have measurable : MeasurableSet (grid.cell cell).domain := measurableSet_Ico
    rw [integrable_indicator_iff measurable]
    exact integrableOn_const (finite cell)
  unfold piecewiseConstant
  rw [integral_finset_sum _ (fun cell _ => integrable cell)]
  apply Finset.sum_congr rfl
  intro cell _
  exact integral_indicator_const (values cell) measurableSet_Ico

theorem Grid.integral_piecewiseConstant (grid : Grid) (values : Fin grid.cells.length → ℝ) :
    (∫ point, grid.piecewiseConstant values point) =
      ∑ cell, volume.real (grid.cell cell).domain * values cell :=
  grid.integral_piecewiseConstant_under values volume (fun _ => by simp [Interval.domain])

theorem CheckedTransfer.conserves_real_integral {selected submitted : Selection}
    (checked : CheckedTransfer selected submitted) :
    (∫ point, selected.receiver.piecewiseConstant (fun cell => (checked.remap cell : ℝ)) point) =
      ∫ point, selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point := by
  have balanced := checked.valid.2.2.2
  have donorLength (cell : Fin selected.donor.cells.length) :
      volume.real (selected.donor.cell cell).domain = (selected.weights.sourceVolume cell : ℝ) :=
    (selected.donor.cell cell).width_is_measure (sub_nonneg.mp (balanced.source_positive cell).le)
  have receiverLength (cell : Fin selected.receiver.cells.length) :
      volume.real (selected.receiver.cell cell).domain = (selected.weights.destinationVolume cell : ℝ) :=
    (selected.receiver.cell cell).width_is_measure (sub_nonneg.mp (balanced.destination_positive cell).le)
  rw [Grid.integral_piecewiseConstant, Grid.integral_piecewiseConstant]
  simp_rw [donorLength, receiverLength]
  exact_mod_cast selected.weights.remap_conserves_integral balanced checked.donorValue

/-- The recovered receiver average is the integral of the actual donor field on that cell, per unit width. -/
theorem CheckedTransfer.receiver_integrates_donor {selected submitted : Selection}
    (checked : CheckedTransfer selected submitted) (receiver : Fin selected.receiver.cells.length) :
    (∫ point in (selected.receiver.cell receiver).domain,
      selected.donor.piecewiseConstant (fun cell => (checked.donorValue cell : ℝ)) point) =
      volume.real (selected.receiver.cell receiver).domain * (checked.remap receiver : ℝ) := by
  let domain := (selected.receiver.cell receiver).domain
  have measurable (cell : Fin selected.donor.cells.length) : MeasurableSet (selected.donor.cell cell).domain :=
    measurableSet_Ico
  have finite (cell : Fin selected.donor.cells.length) :
      (volume.restrict domain) (selected.donor.cell cell).domain ≠ ⊤ := by
    rw [Measure.restrict_apply (measurable cell)]
    have donorFinite : volume (selected.donor.cell cell).domain ≠ ⊤ := by simp [Interval.domain]
    exact ne_top_of_le_ne_top donorFinite (measure_mono Set.inter_subset_left)
  have overlap (cell : Fin selected.donor.cells.length) :
      (volume.restrict domain).real (selected.donor.cell cell).domain = (selected.weights.overlap receiver cell : ℝ) := by
    rw [measureReal_def, Measure.restrict_apply (measurable cell), ← measureReal_def, Set.inter_comm]
    exact (selected.receiver.cell receiver).overlap_is_measure (selected.donor.cell cell)
  have positive := checked.valid.2.2.2.destination_positive receiver
  have width : volume.real (selected.receiver.cell receiver).domain = (selected.weights.destinationVolume receiver : ℝ) :=
    (selected.receiver.cell receiver).width_is_measure (sub_nonneg.mp positive.le)
  rw [selected.donor.integral_piecewiseConstant_under _ (volume.restrict domain) finite]
  simp_rw [overlap]
  rw [width]
  have arithmetic :
      (∑ donor, selected.weights.overlap receiver donor * checked.donorValue donor) =
        selected.weights.destinationVolume receiver * checked.remap receiver := by
    rw [CheckedTransfer.remap, Weights.remap, mul_comm (selected.weights.destinationVolume receiver),
      div_mul_cancel₀ _ positive.ne']
  exact_mod_cast arithmetic

#print axioms Weights.remap_conserves_integral
#print axioms Weights.remap_nonnegative
#print axioms Weights.remap_local_error
#print axioms Interval.width_is_measure
#print axioms Interval.overlap_is_measure
#print axioms CheckedTransfer.check_accepts
#print axioms CheckedTransfer.matchesReceiver_exact
#print axioms Grid.disjoint_domains
#print axioms Grid.integral_piecewiseConstant
#print axioms CheckedTransfer.conserves_real_integral
#print axioms CheckedTransfer.receiver_integrates_donor

end GeoLean.FEM.ConservativeCellTransfer
