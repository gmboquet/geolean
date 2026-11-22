import GeoLean.Analysis

namespace GeoLean.FEM.ConservativeCellTransfer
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

#print axioms Weights.remap_conserves_integral
#print axioms Weights.remap_nonnegative

end GeoLean.FEM.ConservativeCellTransfer
