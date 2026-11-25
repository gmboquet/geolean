import GeoLean.FEM.MixedSquareReplay

/-! The original two-cell report and the independent request must select
the same mesh, material, boundary, load, measure, and continuum quantity. -/

#check GeoLean.FEM.MixedSquareReplay.Checks.resolved_context
#check GeoLean.FEM.MixedSquareReplay.ResolvedContext.load_on_cell
#check GeoLean.FEM.MixedSquareReplay.resolved_original_enclosures
#print axioms GeoLean.FEM.MixedSquareReplay.Checks.resolved_context
#print axioms GeoLean.FEM.MixedSquareReplay.ResolvedContext.load_on_cell
#print axioms GeoLean.FEM.MixedSquareReplay.resolved_original_enclosures
