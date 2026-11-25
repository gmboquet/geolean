import RefinedQoICoverage

namespace RefinedQoIZeroTail

open GeoLean.FEM.RefinedQoICoverage
open private GeoLean.RefinedQoICoverageFixture.original GeoLean.RefinedQoICoverageFixture.trace
  from RefinedQoICoverage

private abbrev original := GeoLean.RefinedQoICoverageFixture.original
private noncomputable abbrev traced := GeoLean.RefinedQoICoverageFixture.trace

private def zeroTail : Selection := { original with radii := { original.radii with terminal := 0 } }

private noncomputable def sameTrace : Trace Bool zeroTail where
  target := traced.target
  mesh := traced.mesh
  solver := traced.solver
  reported := traced.reported

theorem foreign_terminal_allowance_is_refused :
    (CheckedSelection.check original zeroTail).isNone = true := by
  decide +kernel

theorem existing_target_needs_nonzero_terminal_allowance : ¬ sameTrace.NumericalAt false := by
  intro numerical
  have terminal := numerical.2.1
  norm_num [Trace.level, sameTrace, zeroTail, GeoLean.RefinedQoICoverageFixture.original,
    GeoLean.RefinedQoICoverageFixture.trace] at terminal

#print axioms foreign_terminal_allowance_is_refused
#print axioms existing_target_needs_nonzero_terminal_allowance

end RefinedQoIZeroTail
