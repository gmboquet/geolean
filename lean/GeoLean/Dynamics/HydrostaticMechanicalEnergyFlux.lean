import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Signed mechanical-energy transport for a hydrostatic section.
The velocity is positive in the chosen axial direction. Elevation is
relative to the adopted energy datum. -/
namespace GeoLean.Dynamics.HydrostaticMechanicalEnergyFlux

noncomputable def signedFlux (width depth gravity elevation axial transverseEnergy : ℝ) : ℝ :=
  width * depth * axial * (axial ^ 2 / 2 + transverseEnergy + gravity * (depth + elevation))

noncomputable def twoComponentFlux (width depth gravity elevation axial transverse : ℝ) : ℝ :=
  signedFlux width depth gravity elevation axial (transverse ^ 2 / 2)

theorem dry_flux (width gravity elevation axial transverseEnergy : ℝ) :
    signedFlux width 0 gravity elevation axial transverseEnergy = 0 := by
  simp [signedFlux]

theorem axial_difference (width depth gravity elevation left right transverseEnergy : ℝ) :
    signedFlux width depth gravity elevation right transverseEnergy -
      signedFlux width depth gravity elevation left transverseEnergy =
        width * depth * (right - left) *
          ((right ^ 2 + right * left + left ^ 2) / 2 + transverseEnergy + gravity * (depth + elevation)) := by
  unfold signedFlux
  ring

/-- The signed flux is nondecreasing in axial velocity, including when
the two velocities have different signs. -/
theorem axial_monotone {width depth gravity elevation transverseEnergy : ℝ}
    (hw : 0 ≤ width) (hh : 0 ≤ depth) (hg : 0 ≤ gravity) (hz : 0 ≤ elevation)
    (hk : 0 ≤ transverseEnergy) :
    Monotone (fun axial => signedFlux width depth gravity elevation axial transverseEnergy) := by
  intro left right ordered
  change signedFlux width depth gravity elevation left transverseEnergy ≤
    signedFlux width depth gravity elevation right transverseEnergy
  apply sub_nonneg.mp
  rw [axial_difference]
  have quadratic : 0 ≤ (right ^ 2 + right * left + left ^ 2) / 2 := by
    nlinarith only [sq_nonneg (right + left), sq_nonneg right, sq_nonneg left]
  exact mul_nonneg (mul_nonneg (mul_nonneg hw hh) (sub_nonneg.mpr ordered))
    (add_nonneg (add_nonneg quadratic hk) (mul_nonneg hg (add_nonneg hh hz)))

theorem two_component_axial_monotone {width depth gravity elevation : ℝ}
    (transverse : ℝ) (hw : 0 ≤ width) (hh : 0 ≤ depth) (hg : 0 ≤ gravity) (hz : 0 ≤ elevation) :
    Monotone (fun axial => twoComponentFlux width depth gravity elevation axial transverse) :=
  axial_monotone hw hh hg hz (div_nonneg (sq_nonneg transverse) (by norm_num))

theorem transverse_energy_difference (width depth gravity elevation axial first second : ℝ) :
    signedFlux width depth gravity elevation axial second -
      signedFlux width depth gravity elevation axial first =
        width * depth * axial * (second - first) := by
  unfold signedFlux
  ring

theorem transverse_energy_monotone {width depth gravity elevation axial : ℝ}
    (hw : 0 ≤ width) (hh : 0 ≤ depth) (hu : 0 ≤ axial) :
    Monotone (signedFlux width depth gravity elevation axial) := by
  intro first second ordered
  apply sub_nonneg.mp
  rw [transverse_energy_difference]
  exact mul_nonneg (mul_nonneg (mul_nonneg hw hh) hu) (sub_nonneg.mpr ordered)

theorem transverse_energy_antitone {width depth gravity elevation axial : ℝ}
    (hw : 0 ≤ width) (hh : 0 ≤ depth) (hu : axial ≤ 0) :
    Antitone (signedFlux width depth gravity elevation axial) := by
  intro first second ordered
  apply sub_nonpos.mp
  rw [transverse_energy_difference]
  exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hh) hu)
    (sub_nonneg.mpr ordered)

theorem depth_difference (width first second gravity elevation axial transverseEnergy : ℝ) :
    signedFlux width second gravity elevation axial transverseEnergy -
      signedFlux width first gravity elevation axial transverseEnergy =
        width * axial * (second - first) *
          (axial ^ 2 / 2 + transverseEnergy + gravity * (first + second + elevation)) := by
  unfold signedFlux
  ring

theorem depth_change_has_axial_sign {width first second gravity elevation axial transverseEnergy : ℝ}
    (hw : 0 ≤ width) (h₁ : 0 ≤ first) (ordered : first ≤ second)
    (hg : 0 ≤ gravity) (hz : 0 ≤ elevation) (hk : 0 ≤ transverseEnergy) :
    (0 ≤ axial → signedFlux width first gravity elevation axial transverseEnergy ≤
      signedFlux width second gravity elevation axial transverseEnergy) ∧
    (axial ≤ 0 → signedFlux width second gravity elevation axial transverseEnergy ≤
      signedFlux width first gravity elevation axial transverseEnergy) := by
  have headNonneg : 0 ≤ axial ^ 2 / 2 + transverseEnergy + gravity * (first + second + elevation) :=
    add_nonneg (add_nonneg (div_nonneg (sq_nonneg axial) (by norm_num)) hk)
      (mul_nonneg hg (add_nonneg (add_nonneg h₁ (h₁.trans ordered)) hz))
  constructor
  · intro forward
    apply sub_nonneg.mp
    rw [depth_difference]
    exact mul_nonneg (mul_nonneg (mul_nonneg hw forward) (sub_nonneg.mpr ordered)) headNonneg
  · intro reverse
    apply sub_nonpos.mp
    rw [depth_difference]
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hw reverse) (sub_nonneg.mpr ordered))
      headNonneg

end GeoLean.Dynamics.HydrostaticMechanicalEnergyFlux
