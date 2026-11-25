import GeoLean.FEM.SourceWire

/-! The realized simplex problem uses an original load at every finite cell index. -/
namespace GeoLean.FEM.OriginalCellRoster

open Source Source.Wire

theorem original_vertices_and_loads {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    (d + 1 = 2 ∨ d + 1 = 3) ∧
    ∃ good : requested.model.Good d,
      (∀ cell : Fin requested.model.cellCount,
        requested.model.loads[cell.val]? = some (requested.model.load cell)) ∧
      (∀ (cell : Fin requested.model.cellCount) (vertex : Fin (d + 2)) (coordinate : Fin (d + 1)),
        ((requested.model.mesh good).cell cell).vertex vertex coordinate =
          (requested.model.vertices d cell vertex coordinate : ℝ)) ∧
      (requested.model.problem good).Defined ∧ requested.Holds d := by
  obtain ⟨good, _, loads, vertices, defined, enclosed⟩ := certificate.realized_mesh_exact
  refine ⟨certificate.supported_dimension, good, ?_, vertices, defined, enclosed⟩
  intro cell
  have present : cell.val < requested.model.loads.length := by
    rw [loads]
    exact cell.isLt
  simp [Model.load, List.getElem?_eq_getElem present]

#print axioms original_vertices_and_loads

end GeoLean.FEM.OriginalCellRoster
