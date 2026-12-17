import GeoLean.Numerics.DonorSupportPropagation
import GeoLean.Numerics.OrientedTransverseBalance
import GeoLean.Numerics.RealizedRusanovStencil

/-! Transverse momentum transport in a prismatic reach with a fixed surveyed
axis. The dimensionless algebra is phrased per width until cell budgets are
formed. Both end fluxes are signed in the same axial orientation. -/
namespace GeoLean.Numerics.PrismaticTransverseTransport

open DonorSupportPropagation (debit)
open OrientedTransverseBalance (Balance project sum_space)
open RealizedRusanovStencil (faceFlux)
open scoped BigOperators

noncomputable def waterFlux (hL hR uL uR speed : ℝ) : ℝ :=
  debit hL speed uL - debit hR speed (-uR)

/-- Reconstructed depths and axial face speed give the same donor weights
as the water update. Each donor carries its own transverse velocity. -/
noncomputable def transverseFlux (hL hR uL uR vL vR speed : ℝ) : ℝ :=
  debit hL speed uL * vL - debit hR speed (-uR) * vR

theorem donor_weights_nonnegative {hL hR uL uR speed : ℝ}
    (depthL : 0 ≤ hL) (depthR : 0 ≤ hR) (speedL : |uL| ≤ speed) (speedR : |uR| ≤ speed) :
    0 ≤ debit hL speed uL ∧ 0 ≤ debit hR speed (-uR) := by
  have leftSpeed : 0 ≤ speed + uL := by linarith only [neg_abs_le uL, speedL]
  have rightSpeed : 0 ≤ speed + -uR := by linarith only [le_abs_self uR, speedR]
  exact ⟨div_nonneg (mul_nonneg depthL leftSpeed) (by norm_num),
    div_nonneg (mul_nonneg depthR rightSpeed) (by norm_num)⟩

/-- This is the scalar LLF/Rusanov formula with conserved reconstructions
hL*vL and hR*vR and advective flux u*(h*v). -/
theorem transverse_as_rusanov (hL hR uL uR vL vR speed : ℝ) :
    transverseFlux hL hR uL uR vL vR speed =
      faceFlux speed (hL * vL) (hR * vR) (uL * (hL * vL)) (uR * (hR * vR)) := by
  unfold transverseFlux debit faceFlux
  ring

/-- Identical states reproduce physical transport even when the rounded
dissipation speed exceeds the physical speed. -/
theorem transverse_consistent (depth axial transverse speed : ℝ) :
    transverseFlux depth depth axial axial transverse transverse speed =
      depth * axial * transverse := by
  unfold transverseFlux debit
  ring

theorem constant_transverse_velocity (hL hR uL uR transverse speed : ℝ) :
    transverseFlux hL hR uL uR transverse transverse speed =
      waterFlux hL hR uL uR speed * transverse := by
  unfold transverseFlux waterFlux
  ring

theorem dry_face_zero (uL uR vL vR speed : ℝ) :
    transverseFlux 0 0 uL uR vL vR speed = 0 := by
  simp [transverseFlux, DonorSupportPropagation.dry_debit]

inductive Terminal
  | upstream
  | downstream

noncomputable def Terminal.outwardSign : Terminal → ℝ
  | .upstream => -1
  | .downstream => 1

/-- Water remains signed along the reach. The outward sign is used only to
choose the donor. Outflow takes the opening interior transverse velocity. -/
noncomputable def terminalFlux (side : Terminal) (water opening exterior : ℝ) : ℝ :=
  water * (if 0 ≤ side.outwardSign * water then opening else exterior)

theorem terminal_inflow {side : Terminal} {water opening exterior : ℝ}
    (inward : side.outwardSign * water < 0) :
    terminalFlux side water opening exterior = water * exterior := by
  simp [terminalFlux, not_le_of_gt inward]

theorem terminal_outflow {side : Terminal} {water opening exterior : ℝ}
    (outward : 0 ≤ side.outwardSign * water) :
    terminalFlux side water opening exterior = water * opening := by
  simp [terminalFlux, outward]

theorem terminal_zero (side : Terminal) (opening exterior : ℝ) :
    terminalFlux side 0 opening exterior = 0 := by
  simp [terminalFlux]

/-- Extensive storage and width-weighted impulses have the same oriented
balance as the local transverse finite-volume step. -/
theorem prismatic_cell_balance
    {area span width opening closing west east wall source bank : ℝ}
    (step : area * closing = area * opening + span * width * (west - east) + wall + source - bank) :
    Balance (area * opening) (area * closing)
      (span * width * west) (span * width * east) wall source bank := by
  unfold Balance
  linear_combination step

/-- Adjacent cells use one face value, with opposite signs. Area may vary
with cell length, while the prismatic width is common. -/
theorem prismatic_reach_balance (area opening closing face wall source bank : ℕ → ℝ)
    (span width : ℝ) (cells : ℕ)
    (step : ∀ i < cells, area i * closing i =
      area i * opening i + span * width * (face i - face (i + 1)) + wall i + source i - bank i) :
    Balance (∑ i ∈ Finset.range cells, area i * opening i)
      (∑ i ∈ Finset.range cells, area i * closing i) (span * width * face 0) (span * width * face cells)
      (∑ i ∈ Finset.range cells, wall i) (∑ i ∈ Finset.range cells, source i) (∑ i ∈ Finset.range cells, bank i) :=
  sum_space (fun i => area i * opening i) (fun i => area i * closing i)
    (fun i => span * width * face i) wall source bank cells
    (fun i hi => prismatic_cell_balance (step i hi))

theorem paired_bank_projection_cancels (nx ny east north : ℝ) :
    project nx ny (-east) (-north) + project nx ny east north = 0 := by
  unfold project
  ring

end GeoLean.Numerics.PrismaticTransverseTransport
