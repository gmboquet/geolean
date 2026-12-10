import GeoLean.SeaIce.HydrostaticThickness
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Floating thickness from local momentum and interface traction

Depth increases downwards, with sea level at zero. Ice freeboard is the
height of the ice–snow interface above sea level. In a static, horizontally
uniform, plane-parallel layer of constant density, vertical momentum gives
`dP/dz = ρg`, where `P` is the compressive vertical normal stress. This
also applies to a solid without assuming isotropy of its full stress tensor.
A common atmospheric load acts on the top of the snow and the comparison
water column. Contact transmits normal traction across each interface.
-/

namespace GeoLean.SeaIce.LayerMomentumThickness

open Set MeasureTheory
open GeoLean.SeaIce.HydrostaticThickness

/-- A layer's two endpoint tractions are well defined. The local static
momentum equation is imposed only in its interior. -/
structure StaticLayer (stress : ℝ → ℝ) (top bottom gravity density : ℝ) : Prop where
  continuous : ContinuousOn stress (Icc top bottom)
  momentum : ∀ z ∈ Ioo top bottom, HasDerivAt stress (gravity * density) z

theorem StaticLayer.pressure_drop {stress : ℝ → ℝ} {top bottom gravity density : ℝ}
    (layer : StaticLayer stress top bottom gravity density) (ordered : top ≤ bottom) :
    stress bottom - stress top = gravity * density * (bottom - top) := by
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ordered
    layer.continuous layer.momentum (continuous_const.intervalIntegrable top bottom)
  rw [← integral, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- Local field equations and boundary tractions for a column. The water
profile is the hydrostatic reference from sea level down to the keel. -/
def AdmitsEquilibrium (gravity waterDensity iceDensity snowDensity atmosphere
    freeboard snowDepth thickness : ℝ) : Prop :=
  ∃ water ice snow : ℝ → ℝ,
    StaticLayer water 0 (thickness - freeboard) gravity waterDensity ∧
    StaticLayer ice (-freeboard) (thickness - freeboard) gravity iceDensity ∧
    StaticLayer snow (-freeboard - snowDepth) (-freeboard) gravity snowDensity ∧
    water 0 = atmosphere ∧ snow (-freeboard - snowDepth) = atmosphere ∧
    snow (-freeboard) = ice (-freeboard) ∧
    ice (thickness - freeboard) = water (thickness - freeboard)

private theorem affine_layer (pressure top bottom gravity density : ℝ) :
    StaticLayer (fun z => pressure + gravity * density * (z - top)) top bottom gravity density := by
  constructor
  · fun_prop
  · intro z _
    simpa using (((hasDerivAt_id z).sub_const top).const_mul (gravity * density)).const_add pressure

/-- Existence of a stress field satisfying the three local layer laws
and the contact conditions characterizes Fons et al. Eq. (1). In the
reverse implication the fields are constructed explicitly. -/
theorem equilibrium_iff_ice_freeboard (gravity waterDensity iceDensity snowDensity atmosphere
    freeboard snowDepth thickness : ℝ)
    (gPos : 0 < gravity) (densityGap : iceDensity < waterDensity)
    (freeboardNonneg : 0 ≤ freeboard) (keelSubmerged : freeboard ≤ thickness)
    (snowNonneg : 0 ≤ snowDepth) :
    AdmitsEquilibrium gravity waterDensity iceDensity snowDensity atmosphere
      freeboard snowDepth thickness ↔
    thickness = fromIceFreeboard waterDensity iceDensity snowDensity freeboard snowDepth := by
  have eq1 := floating_column_force_balance_iff_eq1 gravity waterDensity iceDensity
    snowDensity freeboard snowDepth thickness gPos.ne' (sub_ne_zero.mpr densityGap.ne')
  constructor
  · rintro ⟨water, ice, snow, waterLayer, iceLayer, snowLayer, waterTop, snowTop,
      snowIce, iceWater⟩
    have waterDrop := waterLayer.pressure_drop (by linarith)
    have iceDrop := iceLayer.pressure_drop (by linarith)
    have snowDrop := snowLayer.pressure_drop (by linarith)
    rw [waterTop] at waterDrop
    rw [iceWater, ← snowIce] at iceDrop
    rw [snowTop] at snowDrop
    apply eq1.mp
    linear_combination -waterDrop + iceDrop + snowDrop
  · intro equation
    have force := eq1.mpr equation
    refine ⟨fun z => atmosphere + gravity * waterDensity * (z - 0),
      fun z => (atmosphere + gravity * snowDensity * snowDepth) +
        gravity * iceDensity * (z - (-freeboard)),
      fun z => atmosphere + gravity * snowDensity * (z - (-freeboard - snowDepth)),
      affine_layer _ _ _ _ _, affine_layer _ _ _ _ _, affine_layer _ _ _ _ _, ?_, ?_, ?_, ?_⟩
    · ring
    · ring
    · ring
    · linear_combination -force

/-- With snow freeboard measured at the top surface, the same local physics
gives Eq. (2) by the geometric conversion of freeboards. -/
theorem equilibrium_iff_snow_freeboard (gravity waterDensity iceDensity snowDensity atmosphere
    freeboard snowDepth thickness : ℝ)
    (gPos : 0 < gravity) (densityGap : iceDensity < waterDensity)
    (freeboardNonneg : 0 ≤ freeboard) (keelSubmerged : freeboard ≤ thickness)
    (snowNonneg : 0 ≤ snowDepth) :
    AdmitsEquilibrium gravity waterDensity iceDensity snowDensity atmosphere
      freeboard snowDepth thickness ↔
    thickness = fromSnowFreeboard waterDensity iceDensity snowDensity
      (freeboard + snowDepth) snowDepth := by
  rw [snow_and_ice_freeboard_equivalent]
  exact equilibrium_iff_ice_freeboard _ _ _ _ _ _ _ _ gPos densityGap
    freeboardNonneg keelSubmerged snowNonneg

/-- Even with the same ice freeboard, densities, gravity and atmospheric
load, the laws admit different ice thicknesses. Both witnesses have
positive snow depth, positive ice thickness and a submerged keel. Lengths
and densities in the witness use a common metre and kg/m³ convention. -/
theorem freeboard_alone_underdetermines_thickness (gravity atmosphere : ℝ)
    (gPos : 0 < gravity) :
    ∃ d₁ h₁ d₂ h₂ : ℝ,
      0 < d₁ ∧ 0 < d₂ ∧ h₁ ≠ h₂ ∧
      AdmitsEquilibrium gravity 1000 900 300 atmosphere 1 d₁ h₁ ∧
      AdmitsEquilibrium gravity 1000 900 300 atmosphere 1 d₂ h₂ := by
  refine ⟨1, 13, 2, 16, by norm_num, by norm_num, by norm_num, ?_, ?_⟩ <;>
    apply (equilibrium_iff_ice_freeboard _ _ _ _ _ _ _ _ gPos
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr <;>
    norm_num [fromIceFreeboard]

#print axioms StaticLayer.pressure_drop
#print axioms equilibrium_iff_ice_freeboard
#print axioms equilibrium_iff_snow_freeboard
#print axioms freeboard_alone_underdetermines_thickness

end GeoLean.SeaIce.LayerMomentumThickness
