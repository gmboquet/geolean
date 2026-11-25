import GeoLean.FEM.ConservativeCellTransfer

namespace GeoLean.FEM.ConservativeCellTransfer

open scoped BigOperators

/-- Each positively overlapping donor contributes its own independently
  justified error radius to the selected receiver's width-normalized bound. -/
theorem CheckedTransfer.receiver_weighted_local_error {selected submitted : Selection}
    (checked : CheckedTransfer selected submitted) (receiver : Fin selected.receiver.cells.length)
    (target : ℚ) (radii : Fin selected.donor.cells.length → ℚ)
    (localBounds : ∀ donor, 0 < selected.weights.overlap receiver donor →
      |checked.donorValue donor - target| ≤ radii donor) :
    |checked.remap receiver - target| ≤ selected.weights.remap radii receiver := by
  let weights := selected.weights
  have balanced : Balanced weights := checked.valid.2.2.2
  have positive := balanced.destination_positive receiver
  have difference : checked.remap receiver - target =
      (∑ donor, weights.overlap receiver donor * (checked.donorValue donor - target)) /
        weights.destinationVolume receiver := by
    change weights.remap checked.donorValue receiver - target = _
    apply (eq_div_iff positive.ne').mpr
    rw [Weights.remap, sub_mul, div_mul_cancel₀ _ positive.ne']
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, balanced.destination_partition, mul_comm target]
  rw [difference, abs_div, abs_of_pos positive]
  change _ ≤ (∑ donor, weights.overlap receiver donor * radii donor) / weights.destinationVolume receiver
  apply (div_le_div_iff_of_pos_right positive).mpr
  calc
    _ ≤ ∑ donor, |weights.overlap receiver donor * (checked.donorValue donor - target)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ donor, weights.overlap receiver donor * radii donor := by
      apply Finset.sum_le_sum
      intro donor _
      have nonnegative := balanced.overlap_nonnegative receiver donor
      rw [abs_mul, abs_of_nonneg nonnegative]
      by_cases overlaps : 0 < weights.overlap receiver donor
      · exact mul_le_mul_of_nonneg_left (localBounds donor overlaps) nonnegative
      · have absent := le_antisymm (le_of_not_gt overlaps) nonnegative
        simp [absent]

#print axioms CheckedTransfer.receiver_weighted_local_error

end GeoLean.FEM.ConservativeCellTransfer
