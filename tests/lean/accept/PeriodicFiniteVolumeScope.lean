import GeoLean.FEM.FiniteVolumeTransport

/-! The exact periodic scalar step keeps the original clock, grid, stencil,
and state with its flux balance, positivity, and quadratic entropy bound. -/

#check GeoLean.FEM.FiniteVolumeTransport.CheckedStep.check_accepts
#check GeoLean.FEM.FiniteVolumeTransport.Parameters.local_flux_balance
#check GeoLean.FEM.FiniteVolumeTransport.Parameters.mass_conserved
#check GeoLean.FEM.FiniteVolumeTransport.Parameters.quadratic_entropy_nonincreasing
#print axioms GeoLean.FEM.FiniteVolumeTransport.CheckedStep.check_accepts
#print axioms GeoLean.FEM.FiniteVolumeTransport.Parameters.local_flux_balance
#print axioms GeoLean.FEM.FiniteVolumeTransport.Parameters.mass_conserved
#print axioms GeoLean.FEM.FiniteVolumeTransport.Parameters.quadratic_entropy_nonincreasing
