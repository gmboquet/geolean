import GeoLean.General.ScientificTypes

namespace GeoLean.RectangularDomainSourceFixture
open GeoLean.General

private def frame : CoordinateFrame :=
  ⟨⟨"rectangular-frame", 0⟩, "reference-frame", 2⟩
private def lower : Fin 2 → ℚ := ![-1, 0]
private def upper : Fin 2 → ℚ := ![2, 3]

private def rectangle : RectangularDomain frame :=
  ⟨lower, upper, by decide +kernel⟩

theorem original_bounds_admit_selected_rectangle :
    RectangularDomain.fromBounds? frame lower upper = some rectangle :=
  RectangularDomain.fromBounds_exact.mpr ⟨rfl, rfl⟩

theorem original_boundary_point_is_admitted : (![2, 0] : Fin 2 → ℚ) ∈ rectangle.membership :=
  (RectangularDomain.mem_fromBounds original_bounds_admit_selected_rectangle _).mpr (by decide +kernel)

theorem exterior_point_is_refused : (![1, 4] : Fin 2 → ℚ) ∉ rectangle.membership := by
  rw [RectangularDomain.mem_fromBounds original_bounds_admit_selected_rectangle]
  decide +kernel

theorem one_reversed_axis_is_refused :
    (RectangularDomain.fromBounds? frame (![-1, 4] : Fin 2 → ℚ) upper).isNone = true := by
  decide +kernel

#print axioms original_bounds_admit_selected_rectangle
#print axioms original_boundary_point_is_admitted
#print axioms exterior_point_is_refused
#print axioms one_reversed_axis_is_refused

end GeoLean.RectangularDomainSourceFixture
