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

theorem admitted_rectangle_real_support :
    IsCompact rectangle.realMembership ∧
      (![2, Real.sqrt 2] : Fin 2 → ℝ) ∈ rectangle.realMembership := by
  refine ⟨rectangle.realMembership_compact, ?_⟩
  rw [RectangularDomain.mem_real_fromBounds original_bounds_admit_selected_rectangle]
  intro axis
  fin_cases axis
  · norm_num [lower, upper]
  · norm_num [lower, upper]
    exact Real.sqrt_le_iff.mpr (by norm_num)

theorem changed_real_coordinate_refused :
    (![2, (7 / 2 : ℝ)] : Fin 2 → ℝ) ∉ rectangle.realMembership := by
  intro admitted
  let vertical : Fin frame.spatialDimension := ⟨1, by decide +kernel⟩
  have bound := (RectangularDomain.mem_real_fromBounds original_bounds_admit_selected_rectangle _
    ).mp admitted vertical
  have upperBound : (7 / 2 : ℝ) ≤ 3 := bound.2
  norm_num at upperBound

theorem original_rectangle_has_volume_nine :
    (MeasureTheory.volume rectangle.realMembership).toReal = (9 : ℝ) := by
  rw [rectangle.realMembership_eq_Icc, Real.volume_Icc_pi_toReal]
  · change (∏ axis : Fin 2, ((upper axis : ℝ) - (lower axis : ℝ))) = 9
    norm_num [upper, lower, Fin.prod_univ_two]
  · intro axis
    exact Rat.cast_le.mpr (rectangle.ordered axis)

private def flatRectangle : RectangularDomain frame :=
  ⟨lower, ![2, 0], by decide +kernel⟩

theorem degenerate_rectangle_has_zero_volume_but_contains_corner :
    MeasureTheory.volume flatRectangle.realMembership = 0 ∧
      (fun axis => (lower axis : ℝ)) ∈ flatRectangle.realMembership := by
  refine ⟨?_, flatRectangle.realMembership_lower⟩
  rw [flatRectangle.volume_realMembership]
  change (∏ axis : Fin 2, ENNReal.ofReal
    (((![2, 0] : Fin 2 → ℚ) axis : ℝ) - (lower axis : ℝ))) = 0
  simp [Fin.prod_univ_two, lower]

#print axioms original_rectangle_has_volume_nine
#print axioms degenerate_rectangle_has_zero_volume_but_contains_corner
#print axioms admitted_rectangle_real_support
#print axioms changed_real_coordinate_refused
#print axioms original_bounds_admit_selected_rectangle
#print axioms original_boundary_point_is_admitted
#print axioms exterior_point_is_refused
#print axioms one_reversed_axis_is_refused

end GeoLean.RectangularDomainSourceFixture
