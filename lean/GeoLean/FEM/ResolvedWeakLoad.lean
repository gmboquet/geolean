import GeoLean.FEM.MixedSquareReplay

/-! The original cell loads determine the weak load on the physical measure. -/
namespace GeoLean.FEM.ResolvedWeakLoad

open MeasureTheory
open E2ETwoCellBalance (mesh)
open MixedSquareProblem (Point source)
open MixedSquareReplay (ResolvedContext)
open scoped BigOperators

theorem integral_against_test {packet claim} (resolved : ResolvedContext packet claim)
    (test : Point → ℝ) (integrableTest : ∀ cell : Fin 2, IntegrableOn test (mesh.cell cell).domain) :
    (∫ point, (source packet : Point → ℝ) point * test point ∂MixedSquareProblem.measure) =
      ∑ cell : Fin 2, (claim.request.model.loads[cell.val]! : ℝ) *
        ∫ point in (mesh.cell cell).domain, test point := by
  have same (cell : Fin 2) :
      (fun point => (source packet : Point → ℝ) point * test point) =ᵐ[volume.restrict (mesh.cell cell).domain]
        (fun point => (claim.request.model.loads[cell.val]! : ℝ) * test point) := by
    filter_upwards [resolved.load_on_cell cell] with point original
    exact congrArg (fun value => value * test point) original
  have integrable (cell : Fin 2) :
      IntegrableOn (fun point => (source packet : Point → ℝ) point * test point) (mesh.cell cell).domain :=
    ((integrableTest cell).const_mul _).congr (same cell).symm
  calc
    _ = (∫ point, (source packet : Point → ℝ) point * test point ∂volume.restrict mesh.domain) :=
      congrArg (fun measure : Measure Point => ∫ point, (source packet : Point → ℝ) point * test point ∂measure)
        resolved.measure_exact
    _ = _ := ?_
  rw [mesh.integral_sum _ integrable]
  apply Finset.sum_congr rfl
  intro cell _
  rw [integral_congr_ae (same cell), integral_const_mul]

#print axioms integral_against_test

end GeoLean.FEM.ResolvedWeakLoad
