import Mathlib.Tactic

/-!
# Two-point diffusive contact on an oriented face

The two adjacent cells supply potentials and positive normal conductances.
The interface has a common potential and a signed transfer. The hypotheses
refer to the chosen two-point contact approximation. Physical regularity,
geometric alignment, constitutive applicability and spatial truncation
error must be established separately.
-/

namespace GeoLean.Continuum.TwoPointDiffusion

def contactPotential (leftConductance rightConductance left right : ℚ) : ℚ :=
  (leftConductance * left + rightConductance * right) /
    (leftConductance + rightConductance)

def effectiveConductance (leftConductance rightConductance : ℚ) : ℚ :=
  leftConductance * rightConductance / (leftConductance + rightConductance)

def outwardFlux (leftConductance rightConductance left right : ℚ) : ℚ :=
  effectiveConductance leftConductance rightConductance * (left - right)

theorem effectiveConductance_pos (gL gR : ℚ) (hL : 0 < gL) (hR : 0 < gR) :
    0 < effectiveConductance gL gR :=
  div_pos (mul_pos hL hR) (add_pos hL hR)

theorem solves_contact (gL gR left right : ℚ) (hL : 0 < gL) (hR : 0 < gR) :
    gL * contactPotential gL gR left right + outwardFlux gL gR left right = gL * left ∧
    gR * contactPotential gL gR left right - outwardFlux gL gR left right = gR * right := by
  have nonzero : gL + gR ≠ 0 := ne_of_gt (add_pos hL hR)
  constructor <;> unfold contactPotential outwardFlux effectiveConductance <;>
    field_simp [nonzero] <;> ring

theorem contact_is_unique (gL gR left right trace flow : ℚ)
    (hL : 0 < gL) (hR : 0 < gR)
    (leftLaw : gL * trace + flow = gL * left)
    (rightLaw : gR * trace - flow = gR * right) :
    trace = contactPotential gL gR left right ∧
    flow = outwardFlux gL gR left right := by
  have combined : trace * (gL + gR) = gL * left + gR * right := by
    calc
      trace * (gL + gR) = (gL * trace + flow) + (gR * trace - flow) := by ring
      _ = gL * left + gR * right := by rw [leftLaw, rightLaw]
  have hTrace : trace = contactPotential gL gR left right :=
    (eq_div_iff (ne_of_gt (add_pos hL hR))).2 combined
  have hFlux : gL * trace + outwardFlux gL gR left right = gL * left := by
    rw [hTrace]
    exact (solves_contact gL gR left right hL hR).1
  exact ⟨hTrace, add_left_cancel (leftLaw.trans hFlux.symm)⟩

theorem supported_flux_bounds (gL gR left right leftLo leftHi rightLo rightHi : ℚ)
    (hL : 0 < gL) (hR : 0 < gR)
    (hLeft : leftLo ≤ left ∧ left ≤ leftHi)
    (hRight : rightLo ≤ right ∧ right ≤ rightHi) :
    outwardFlux gL gR leftLo rightHi ≤ outwardFlux gL gR left right ∧
    outwardFlux gL gR left right ≤ outwardFlux gL gR leftHi rightLo := by
  have nonnegative := le_of_lt (effectiveConductance_pos gL gR hL hR)
  exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub hLeft.1 hRight.2) nonnegative,
    mul_le_mul_of_nonneg_left (sub_le_sub hLeft.2 hRight.1) nonnegative⟩

/-- Signed algebraic residuals determine the flux defect of an inexact local
solution. Both rows use the same oriented flow and common interface potential. -/
theorem algebraic_flux_defect (gL gR left right trace flow : ℚ)
    (hL : 0 < gL) (hR : 0 < gR) :
    (gL + gR) * (flow - outwardFlux gL gR left right) =
      gR * (gL * trace + flow - gL * left) -
        gL * (gR * trace - flow - gR * right) := by
  have laws := solves_contact gL gR left right hL hR
  calc
    _ = gR * (gL * trace + flow -
          (gL * contactPotential gL gR left right + outwardFlux gL gR left right)) -
        gL * (gR * trace - flow -
          (gR * contactPotential gL gR left right - outwardFlux gL gR left right)) := by ring
    _ = _ := by rw [laws.1, laws.2]

/-- Reversing the face orientation exchanges the neighbours and reverses
the transfer sign. -/
theorem reverse_orientation (gL gR left right : ℚ) :
    outwardFlux gR gL right left = -outwardFlux gL gR left right := by
  unfold outwardFlux effectiveConductance
  rw [mul_comm gR gL, add_comm gR gL]
  ring

#print axioms effectiveConductance_pos
#print axioms solves_contact
#print axioms contact_is_unique
#print axioms supported_flux_bounds
#print axioms algebraic_flux_defect
#print axioms reverse_orientation

end GeoLean.Continuum.TwoPointDiffusion
