import GeoLean.Continuum.OrientedMeshConservation
import GeoLean.Dynamics.VacuumMomentumFluxSecant
import Mathlib.Tactic

/-! Exact scalar-component identities for freezing the realized Rusanov face
speeds on a conservative Cartesian support. A speed change remains a signed
consistency term. No continuity of the speed-selection rule is assumed. -/
namespace GeoLean.Numerics.RealizedRusanovStencil

open scoped BigOperators
open GeoLean.Dynamics.DepthIntegratedMomentumSplit (AdmissibleMomentum)
open GeoLean.Dynamics.VacuumMomentumFluxSecant (momentumFlux momentum_flux_difference_bound velocity)

noncomputable def faceFlux (speed left right physicalLeft physicalRight : ℝ) : ℝ :=
  (physicalLeft + physicalRight + speed * (left - right)) / 2

theorem speed_substitution (native projected left right physicalLeft physicalRight : ℝ) :
    faceFlux native left right physicalLeft physicalRight -
      faceFlux projected left right physicalLeft physicalRight =
        (native - projected) * (left - right) / 2 := by
  unfold faceFlux
  ring

theorem realized_face_difference
    (native projected left right referenceLeft referenceRight fL fR fRefL fRefR : ℝ) :
    faceFlux native left right fL fR - faceFlux projected referenceLeft referenceRight fRefL fRefR =
      (faceFlux native left right fL fR - faceFlux native referenceLeft referenceRight fRefL fRefR) +
        (native - projected) * (referenceLeft - referenceRight) / 2 := by
  unfold faceFlux
  ring

/-- Swapping the reference endpoints changes the sign of the speed correction.
The correction is zero on a reflecting wall for the depth component,
whose reflected state equals the interior depth. -/
theorem speed_correction_reverses (native projected left right : ℝ) :
    (native - projected) * (right - left) / 2 =
      -((native - projected) * (left - right) / 2) := by
  ring

/-- Use each exact signed correction once on either side of the same oriented
face. Boundary terms have a separate ledger. -/
theorem signed_speed_corrections_cancel
    {Cell Edge : Type} [Fintype Cell] [Fintype Edge] [DecidableEq Cell]
    (mesh : Continuum.OrientedMeshConservation.Mesh Cell Edge)
    (length native projected left right : Edge → ℚ) :
    let correction := fun f => length f * (native f - projected f) * (left f - right f) / 2
    (∑ cell : Cell, (Continuum.OrientedMeshConservation.incoming mesh correction cell -
      Continuum.OrientedMeshConservation.outgoing mesh correction cell)) = 0 := by
  exact Continuum.OrientedMeshConservation.internal_flux_cancels mesh _

/-- The opening cell's two equal physical flux terms cancel in each
coordinate. The center weight uses all four realized face speeds, which
may differ even in one Cartesian direction. -/
theorem frozen_rectangular_stencil
    (cx cy westSpeed eastSpeed southSpeed northSpeed center west east south north
      fCenterX fCenterY fWest fEast fSouth fNorth : ℝ) :
    center + cx * (faceFlux westSpeed west center fWest fCenterX -
        faceFlux eastSpeed center east fCenterX fEast) +
      cy * (faceFlux southSpeed south center fSouth fCenterY -
        faceFlux northSpeed center north fCenterY fNorth) =
    (1 - cx * (westSpeed + eastSpeed) / 2 - cy * (southSpeed + northSpeed) / 2) * center +
      cx * (westSpeed * west + fWest) / 2 + cx * (eastSpeed * east - fEast) / 2 +
      cy * (southSpeed * south + fSouth) / 2 + cy * (northSpeed * north - fNorth) / 2 := by
  unfold faceFlux
  ring

theorem frozen_donor_difference_bound
    {speed sign U P fU fP : ℝ} (hs : 0 ≤ speed) (hSign : |sign| ≤ 1) :
    |(speed * U + sign * fU) - (speed * P + sign * fP)| ≤
      speed * |U - P| + |fU - fP| := by
  rw [show (speed * U + sign * fU) - (speed * P + sign * fP) =
    speed * (U - P) + sign * (fU - fP) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hs]
  exact add_le_add_left ((mul_le_mul_of_nonneg_right hSign (abs_nonneg (fU - fP))).trans_eq
    (one_mul _)) _

/-- The donor bound uses the vacuum-safe physical momentum secant. It stays
uniform in the lower depth, while the realized speed is held fixed. -/
theorem momentum_donor_difference_bound
    {speed sign pressure hL hR nL nR qL qR H Vn Vj : ℝ}
    (hs : 0 ≤ speed) (hSign : |sign| ≤ 1) (hp : 0 ≤ pressure)
    (left : AdmissibleMomentum hL nL qL) (right : AdmissibleMomentum hR nR qR)
    (hLmax : hL ≤ H) (hRmax : hR ≤ H)
    (nl : |velocity hL nL| ≤ Vn) (nr : |velocity hR nR| ≤ Vn)
    (ql : |velocity hL qL| ≤ Vj) (qr : |velocity hR qR| ≤ Vj) :
    |(speed * qR + sign * momentumFlux pressure hR nR qR) -
        (speed * qL + sign * momentumFlux pressure hL nL qL)| ≤
      speed * |qR - qL| +
        ((Vn * Vj + pressure * H) * |hR - hL| + Vj * |nR - nL| + Vn * |qR - qL|) := by
  exact (frozen_donor_difference_bound hs hSign).trans
    (add_le_add_left (momentum_flux_difference_bound hp left right hLmax hRmax nl nr ql qr) _)

/-- Keep the speed and reference defects signed until after summing them. -/
theorem adaptive_error_step
    {native frozen projected target inherited : ℝ} (hInherited : |native - frozen| ≤ inherited) :
    |native - target| ≤ inherited + |(projected - target) + (frozen - projected)| := by
  rw [show native - target = (native - frozen) + ((projected - target) + (frozen - projected)) by ring]
  exact (abs_add_le _ _).trans (add_le_add_right hInherited _)

end GeoLean.Numerics.RealizedRusanovStencil
