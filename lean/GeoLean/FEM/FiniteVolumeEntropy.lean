import GeoLean.FEM.FiniteVolumeTransport

/-! Exact quadratic entropy loss for the original periodic scalar update. -/
namespace GeoLean.FEM.FiniteVolumeEntropy

open FiniteVolumeTransport
open scoped BigOperators

theorem entropy_decrease {Cell : Type*} [Fintype Cell] (parameters : Parameters)
    (upstream : Equiv.Perm Cell) (field : Cell → ℚ) :
    (∑ cell, field cell ^ 2) - (∑ cell, parameters.advance upstream field cell ^ 2) =
      parameters.courant * (1 - parameters.courant) *
        ∑ cell, (field cell - field (upstream cell)) ^ 2 := by
  calc
    _ = ∑ cell, (parameters.advance upstream (fun index => field index ^ 2) cell -
        parameters.advance upstream field cell ^ 2) := by
      rw [Finset.sum_sub_distrib, parameters.advance_preserves_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro cell _
      unfold Parameters.advance
      ring

#print axioms entropy_decrease

end GeoLean.FEM.FiniteVolumeEntropy
