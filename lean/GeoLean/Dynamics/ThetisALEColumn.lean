import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# Thetis affine mesh motion on a vertical column

Kärnä et al. (2018), physical PDF page 7 (printed page 4365), Eqs. (34)–(35).
The free surface used by the mesh map is the continuous projection of
the discrete elevation. Bathymetry is fixed across the update, both columns
are wet, and geometry stretches uniformly in the vertical direction.
-/

namespace GeoLean.Dynamics.ThetisALEColumn

open Set

noncomputable def meshCoordinate (bathymetry elevation referenceHeight : ℝ) : ℝ :=
  referenceHeight + elevation * ((referenceHeight + bathymetry) / bathymetry)

noncomputable def meshVelocity
    (bathymetry oldElevation newElevation timestep referenceHeight : ℝ) : ℝ :=
  ((newElevation - oldElevation) / timestep) *
    ((referenceHeight + bathymetry) / bathymetry)

private theorem mesh_coordinate_eq_affine
    {bathymetry : ℝ} (hbathymetry : bathymetry ≠ 0)
    (elevation referenceHeight : ℝ) :
    meshCoordinate bathymetry elevation referenceHeight =
      ((bathymetry + elevation) / bathymetry) * (referenceHeight + bathymetry) -
        bathymetry := by
  unfold meshCoordinate
  field_simp
  ring

/-- The Eq. (34) stretch maps the reference column to the physical column,
fixes the seabed, and is strictly increasing in the wet regime. -/
theorem maps_wet_column
    {bathymetry elevation : ℝ} (hbathymetry : 0 < bathymetry)
    (hwet : -bathymetry < elevation) :
    MapsTo (meshCoordinate bathymetry elevation) (Icc (-bathymetry) 0)
      (Icc (-bathymetry) elevation) ∧
    meshCoordinate bathymetry elevation (-bathymetry) = -bathymetry ∧
    meshCoordinate bathymetry elevation 0 = elevation ∧
    StrictMono (meshCoordinate bathymetry elevation) := by
  have hscale : 0 < (bathymetry + elevation) / bathymetry :=
    div_pos (by linarith) hbathymetry
  have hmono : StrictMono (meshCoordinate bathymetry elevation) := by
    intro x y hxy
    rw [mesh_coordinate_eq_affine hbathymetry.ne', mesh_coordinate_eq_affine hbathymetry.ne']
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left (add_lt_add_right hxy bathymetry)
      hscale) bathymetry
  have hbottom : meshCoordinate bathymetry elevation (-bathymetry) = -bathymetry := by
    simp [meshCoordinate]
  have hsurface : meshCoordinate bathymetry elevation 0 = elevation := by
    simp [meshCoordinate, hbathymetry.ne']
  refine ⟨?_, hbottom, hsurface, hmono⟩
  intro z hz
  refine ⟨?_, ?_⟩
  · simpa only [hbottom] using hmono.monotone hz.1
  · simpa only [hsurface] using hmono.monotone hz.2

/-- Eq. (35) is the exact step-average motion of the Eq. (34) mesh
coordinate at fixed reference height. -/
theorem mesh_velocity_eq_coordinate_difference
    {bathymetry oldElevation newElevation timestep referenceHeight : ℝ} :
    meshVelocity bathymetry oldElevation newElevation timestep referenceHeight =
      (meshCoordinate bathymetry newElevation referenceHeight -
        meshCoordinate bathymetry oldElevation referenceHeight) / timestep := by
  simp only [meshCoordinate, meshVelocity, div_eq_mul_inv]
  ring

/-- Change of vertical integration variable for Eq. (34). This establishes
the geometric Jacobian factor on one column before choosing any quadrature
or DG tracer operator. -/
theorem integral_eq_stretched_integral
    {bathymetry elevation : ℝ} (hbathymetry : 0 < bathymetry)
    (profile : ℝ → ℝ) :
    (∫ z in -bathymetry..elevation, profile z) =
      ((bathymetry + elevation) / bathymetry) *
        ∫ z in -bathymetry..(0 : ℝ), profile (meshCoordinate bathymetry elevation z) := by
  let scale := (bathymetry + elevation) / bathymetry
  have hshape (z : ℝ) : meshCoordinate bathymetry elevation z =
      scale * z + elevation := by
    rw [mesh_coordinate_eq_affine hbathymetry.ne']
    dsimp [scale]
    field_simp
    ring
  have hbottom : scale * (-bathymetry) + elevation = -bathymetry := by
    rw [← hshape]
    simp [meshCoordinate]
  simpa only [hshape, hbottom, mul_zero, zero_add, smul_eq_mul] using
    (intervalIntegral.smul_integral_comp_mul_add (a := -bathymetry) (b := 0)
      profile scale elevation).symm

#print axioms maps_wet_column
#print axioms mesh_velocity_eq_coordinate_difference
#print axioms integral_eq_stretched_integral

end GeoLean.Dynamics.ThetisALEColumn
