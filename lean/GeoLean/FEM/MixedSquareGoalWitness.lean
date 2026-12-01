import GeoLean.FEM.MixedSquareAffineMoments
import GeoLean.FEM.MixedSquareBilinear

/-! The refined goal enclosure for the same registered two-triangle packet.
The original weak load and output remain fixed. The new primal flux is
equilibrated and the adjoint correction carries zero load. -/
namespace GeoLean.FEM.MixedSquareGoalWitness

open MeasureTheory
open scoped InnerProductSpace
open GeoLean.FEM.AnisotropicSource (Packet EnergyDual Vec2)
open GeoLean.FEM.MixedSquareProblem
open GeoLean.FEM.MixedSquareQoI (Enclosure correctedOutput weights piecewise)
open GeoLean.FEM.MixedSquareAffineMoments

noncomputable section
set_option maxHeartbeats 5000000

def primalPacket (packet : Packet) : Packet :=
  { packet with flux := [⟨⟨3/4, 3/4⟩, -1/2⟩, ⟨⟨1, 1⟩, -1⟩] }

def adjointCorrection (packet : Packet) : Packet :=
  { packet with
    model := { packet.model with loads := [0, 0] }
    flux := [⟨⟨1/2, -1/2⟩, 0⟩, ⟨⟨0, 0⟩, 0⟩] }

private def bilinearCoefficients (amplitude : ℚ) : Coefficients :=
  ofPhysical (fun _ coordinate => if coordinate = 0 then ![0, 0, amplitude] else ![0, amplitude, 0])

private theorem bilinear_onCells (amplitude : ℚ) :
    OnCells (gradients (MixedSquareBilinear.trial (amplitude : ℝ))) (bilinearCoefficients amplitude) := by
  intro cell
  filter_upwards [ae_mono (cell_measure_le cell) (MixedSquareBilinear.gradients_trial (amplitude : ℝ))]
    with point represented
  rw [represented, bilinearCoefficients, cellField_ofPhysical]
  apply congrArg (CartesianBridge.toVector 1)
  funext coordinate
  fin_cases coordinate <;> simp [Fin.sum_univ_two]

private def originalWeights : Fin 2 → Fin 2 → ℚ :=
  fun cell => if cell = 0 then ![1, 0] else ![0, 1/2]

private theorem weights_onCells (qoi : EnergyDual) (selected : qoi.weights = [⟨1, 0⟩, ⟨0, 1/2⟩]) :
    OnCells (piecewise (weights qoi)) (constant originalWeights) := by
  intro cell
  filter_upwards [MixedSquareQoI.output_weight_on_cell qoi cell] with point represented
  rw [represented, cellField_constant]
  apply congrArg (CartesianBridge.toVector 1)
  funext coordinate
  fin_cases cell <;> fin_cases coordinate <;> simp [weights, originalWeights, selected]

private theorem primal_checked (packet : Packet) (checked : E2ETwoCellBalance.Conditions packet)
    (loads : packet.model.loads = [1, 2]) : E2ETwoCellBalance.Conditions (primalPacket packet) := by
  refine ⟨checked.1, checked.2.1, checked.2.2.1, checked.2.2.2.1, rfl, ?_, ?_, ?_, ?_⟩
  · intro cell
    fin_cases cell <;> simp [primalPacket, E2ETwoCellBalance.cellLoad, E2ETwoCellBalance.drift, loads] <;> norm_num
  all_goals
    dsimp [E2ETwoCellBalance.faceTrace, E2ETwoCellBalance.referenceOffset,
      E2ETwoCellBalance.physicalOffset, E2ETwoCellBalance.drift, primalPacket]
    decide +kernel

private theorem correction_checked (packet : Packet) (checked : E2ETwoCellBalance.Conditions packet) :
    E2ETwoCellBalance.Conditions (adjointCorrection packet) := by
  refine ⟨checked.1, checked.2.1, checked.2.2.1, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals
    dsimp [E2ETwoCellBalance.faceTrace, E2ETwoCellBalance.referenceOffset,
      E2ETwoCellBalance.physicalOffset, E2ETwoCellBalance.drift, E2ETwoCellBalance.cellLoad, adjointCorrection]
    decide +kernel

theorem same_packet_enclosure (packet : Packet) (qoi : EnergyDual)
    (checked : E2ETwoCellBalance.Conditions packet) (loads : packet.model.loads = [1, 2])
    (selected : packet.qoi = some qoi) (offset : qoi.offset = 0)
    (selectedWeights : qoi.weights = [⟨1, 0⟩, ⟨0, 1/2⟩]) :
    Enclosure packet (332092578190351/15000000000000000) (6542907421809649/15000000000000000) := by
  let primal := primalPacket packet
  let correction := adjointCorrection packet
  let trial := MixedSquareBilinear.trial (11/16)
  let adjoint := MixedSquareBilinear.trial (1/2)
  have primalChecked := primal_checked packet checked loads
  have correctionChecked := correction_checked packet checked
  have sameLoad : source primal = source packet := MixedSquareBilinear.source_eq_of_loads rfl
  have noLoad : source correction = 0 := MixedSquareBilinear.source_zero_of_loads rfl
  have primalTrial : OnCells (gradients trial) (bilinearCoefficients (11/16)) := by
    convert bilinear_onCells (11/16) using 1 <;> norm_num [trial]
  have adjointTrial : OnCells (gradients adjoint) (bilinearCoefficients (1/2)) := by
    convert bilinear_onCells (1/2) using 1 <;> norm_num [adjoint]
  have primalFlux := packet_flux_onCells primal
  have correctionFlux := packet_flux_onCells correction
  have goalField := weights_onCells qoi selectedWeights
  have primalBound : ‖flux primal - gradients trial‖ ≤ (22678689/50000000 : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_sq_of_ae (primalFlux.sub primalTrial)]
    have computed : normMoment (packetFluxCoefficients primal - bilinearCoefficients (11/16)) = 79/384 := by
      dsimp [packetFluxCoefficients, E2ETwoCellBalance.physicalOffset, E2ETwoCellBalance.drift, primal, primalPacket]
      decide +kernel
    rw [computed]
    norm_num
  have adjointBound : ‖piecewise (weights qoi) - gradients adjoint - flux correction‖ ≤
      (45643547/100000000 : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [norm_sq_of_ae ((goalField.sub adjointTrial).sub correctionFlux)]
    have computed : normMoment
        (constant originalWeights - bilinearCoefficients (1/2) - packetFluxCoefficients correction) = 5/24 := by
      dsimp [packetFluxCoefficients, E2ETwoCellBalance.physicalOffset, E2ETwoCellBalance.drift,
        correction, adjointCorrection]
      decide +kernel
    rw [computed]
    norm_num
  have loadIdentity : (problem (source packet)).load adjoint = ⟪flux primal, gradients adjoint⟫_ℝ := by
    have equilibrium := congrArg (fun f : Space →L[ℝ] ℝ => f adjoint)
      (packet_equilibrium primal primalChecked)
    change ⟪flux primal, gradients adjoint⟫_ℝ = (problem (source primal)).load adjoint at equilibrium
    rw [sameLoad] at equilibrium
    exact equilibrium.symm
  have center : correctedOutput packet qoi trial adjoint = 11/48 := by
    rw [correctedOutput, MixedSquareQoI.output, offset, Rat.cast_zero, zero_add, loadIdentity,
      pairing_of_ae goalField primalTrial, pairing_of_ae primalFlux adjointTrial,
      pairing_of_ae primalTrial adjointTrial]
    have trialOutput : pairMoment (constant originalWeights) (bilinearCoefficients (11/16)) = 11/48 := by
      decide +kernel
    have residualFlux : pairMoment (packetFluxCoefficients primal) (bilinearCoefficients (1/2)) = 11/48 := by
      dsimp [packetFluxCoefficients, E2ETwoCellBalance.physicalOffset, E2ETwoCellBalance.drift, primal, primalPacket]
      decide +kernel
    have primaryAdjoint : pairMoment (bilinearCoefficients (11/16)) (bilinearCoefficients (1/2)) = 11/48 := by
      decide +kernel
    rw [trialOutput, residualFlux, primaryAdjoint]
    norm_num
  refine MixedSquareQoI.corrected_packet_enclosure packet primal correction qoi selected trial adjoint
    primalChecked correctionChecked sameLoad noLoad primalBound adjointBound ?_ ?_
  all_goals rw [center] <;> norm_num

#print axioms same_packet_enclosure

end
end GeoLean.FEM.MixedSquareGoalWitness
