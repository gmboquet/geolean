import GeoLean.Analysis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace GeoLean.FEM.ConservativeCellTransfer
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

#print axioms Weights.remap_conserves_integral
#print axioms Weights.remap_nonnegative
#print axioms Weights.remap_local_error
#print axioms Interval.width_is_measure
#print axioms Interval.overlap_is_measure

end GeoLean.FEM.ConservativeCellTransfer
