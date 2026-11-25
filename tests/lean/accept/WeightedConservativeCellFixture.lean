import GeoLean.FEM.ConservativeCellTransferError
import ConservativeCellTransfer

namespace GeoLean.WeightedConservativeCellFixture

open GeoLean.FEM.ConservativeCellTransfer
open private GeoLean.ConservativeCellTransferFixture.selected
  GeoLean.ConservativeCellTransferFixture.checked from ConservativeCellTransfer

private abbrev selected := GeoLean.ConservativeCellTransferFixture.selected
private abbrev checked := GeoLean.ConservativeCellTransferFixture.checked

private def middle : Fin selected.receiver.cells.length := ⟨1, by decide +kernel⟩

private def radii (donor : Fin selected.donor.cells.length) : ℚ :=
  if donor.val = 0 then 1 else 5

theorem exact_original_receiver_overlaps :
    List.ofFn selected.weights.destinationVolume = [1 / 2, 1, 1 / 2] ∧
      List.ofFn (fun receiver => List.ofFn (selected.weights.overlap receiver)) =
        [[1 / 2, 0], [1 / 2, 1 / 2], [0, 1 / 2]] := by
  decide +kernel

theorem exact_weighted_receiver_bounds :
    List.ofFn (selected.weights.remap radii) = [1, 3, 5] ∧
      List.ofFn checked.remap = [2, 4, 6] := by
  decide +kernel

theorem middle_receiver_attains_weighted_bound :
    |checked.remap middle - 1| = 3 ∧
      |checked.remap middle - 1| ≤ selected.weights.remap radii middle := by
  refine ⟨by decide +kernel, ?_⟩
  apply checked.receiver_weighted_local_error
  intro donor _
  fin_cases donor <;> decide +kernel

#print axioms exact_original_receiver_overlaps
#print axioms exact_weighted_receiver_bounds
#print axioms middle_receiver_attains_weighted_bound

end GeoLean.WeightedConservativeCellFixture
