import W42ResolvedOriginalProof

namespace GeoLean.ResolvedMixedContextFixture
open GeoLean.FEM.AnisotropicSource GeoLean.FEM.MixedSquareReplay
open MixedSquareInput
open MeasureTheory

set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

theorem resolved_original_report_and_request :
    ResolvedFromOriginal bits originalReportBytes originalRequestBytes expected :=
  resolved

theorem absolute_bound_and_exact_scientific_inputs :
    expected.request.model.loads = [3, 9 / 4] ∧
    expected.request.model.mesh.materials =
      [.constant ⟨1, 0, 0, 1⟩, .constant ⟨1, 0, 0, 1⟩] ∧
    expected.request.model.mesh.boundaries = [⟨0, 1, .dirichlet⟩, ⟨1, 3, .neumann⟩,
      ⟨2, 3, .neumann⟩, ⟨0, 2, .dirichlet⟩] ∧
    expected.coordinateRadius = 3 / 16 ∧ expected.discreteOutput = 3 / 32 ∧
      expected.lower = -(125 / 64) ∧ expected.upper = 131 / 64 := by
  decide +kernel

theorem same_actual_measure_and_continuum_enclosure :
    GeoLean.FEM.MixedSquareProblem.measure = volume.restrict GeoLean.FEM.E2ETwoCellBalance.mesh.domain ∧
      GeoLean.FEM.MixedSquareQoI.Enclosure packet expected.lower expected.upper :=
  ⟨checked.resolved_context.measure_exact, checked.enclosures.continuumOutput⟩

#print axioms resolved_original_report_and_request
#print axioms absolute_bound_and_exact_scientific_inputs
#print axioms same_actual_measure_and_continuum_enclosure

end GeoLean.ResolvedMixedContextFixture
