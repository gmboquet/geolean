import GeoLean.FEM.MixedSquareP1

/-! The packet's affine gradient output on the real mixed weak solution.
Both the output at the conforming trial and the dual norm are exact cell
moments. The original radius combines the certified continuum energy error
with the norm of that same output's dual. -/
namespace GeoLean.FEM.MixedSquareQoI

open MeasureTheory Set
open scoped InnerProductSpace
open GeoLean.FEM.SimplexIntegration
open GeoLean.FEM.MixedSquareProblem
open GeoLean.FEM.AnisotropicSource (Packet EnergyDual FiniteValid QoiValid qoiCenter dualNormSquared)

noncomputable section

private theorem piecewise_memLp (weights : Fin 2 → Fin 2 → ℚ) :
    MemLp (fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.mesh.constantGradient weights x))
      2 measure :=
  ((E2ETwoCellBalance.mesh.constantGradient_memLp weights).mono_measure
    (show MixedSquareProblem.measure ≤ volume from Measure.restrict_le_self)).continuousLinearMap_comp
      (CartesianBridge.toVector 1).toContinuousLinearMap

def piecewise (weights : Fin 2 → Fin 2 → ℚ) : Gradients :=
  (piecewise_memLp weights).toLp
    (fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.mesh.constantGradient weights x))

private theorem piecewise_ae (weights : Fin 2 → Fin 2 → ℚ) : (piecewise weights : Point → Vector)
    =ᵐ[measure] fun x => CartesianBridge.toVector 1 (E2ETwoCellBalance.mesh.constantGradient weights x) :=
  (piecewise_memLp weights).coeFn_toLp

def pairMoment (first second : Fin 2 → Fin 2 → ℚ) : ℚ :=
  ∑ i, (∑ j,first i j*second i j)/2

theorem piecewise_pairing (first second : Fin 2 → Fin 2 → ℚ) :
    ⟪piecewise first,piecewise second⟫_ℝ = (pairMoment first second : ℝ) := by
  let localMoment := fun i : Fin 2 => ∑ j : Fin 2,(first i j : ℝ)*(second i j : ℝ)
  let product := fun x => ∑ j : Fin 2,
    E2ETwoCellBalance.mesh.constantGradient first x j * E2ETwoCellBalance.mesh.constantGradient second x j
  have represented : ⟪piecewise first,piecewise second⟫_ℝ = ∫ x,product x ∂measure := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [piecewise_ae first,piecewise_ae second] with x firstValue secondValue
    rw [firstValue,secondValue]
    simp [product,PiLp.inner_apply,CartesianBridge.toVector_apply,RCLike.inner_apply,mul_comm]
  have onCell (i : Fin 2) :
      product =ᵐ[volume.restrict (E2ETwoCellBalance.mesh.cell i).domain]
        fun _ => localMoment i := by
    filter_upwards [
      E2ETwoCellBalance.mesh.field_ae_cell (fun k _ j => (first k j : ℝ)) i,
      E2ETwoCellBalance.mesh.field_ae_cell (fun k _ j => (second k j : ℝ)) i] with x firstValue secondValue
    simp only [product,localMoment,SeparatedMesh.constantGradient,firstValue,secondValue]
  have integrable (i : Fin 2) : IntegrableOn product (E2ETwoCellBalance.mesh.cell i).domain := by
    letI : IsFiniteMeasure (volume.restrict (E2ETwoCellBalance.mesh.cell i).domain) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (E2ETwoCellBalance.mesh.cell i).domain_compact.measure_lt_top⟩
    exact (integrable_const (localMoment i)).congr (onCell i).symm
  rw [represented,MixedSquareProblem.measure,← E2ETwoCellBalance.domain_eq_square,
    E2ETwoCellBalance.mesh.integral_sum _ integrable]
  simp only [pairMoment,Rat.cast_sum,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_congr_ae (onCell i),integral_const,measureReal_restrict_apply_univ,
    Cell.volume,E2ETwoCellBalance.jacobian_one]
  norm_num [localMoment,smul_eq_mul] <;> ring

def weights (qoi : EnergyDual) (i : Fin 2) : Fin 2 → ℚ :=
  let weight := qoi.weights[i.val]!
  ![weight.x,weight.y]

def output (qoi : EnergyDual) (state : Space) : ℝ :=
  (qoi.offset : ℝ) + ⟪piecewise (weights qoi),gradients state⟫_ℝ

open E2ETwoCellBalance (mesh)

def weightVector (qoi : EnergyDual) (cell : Fin 2) : Vector :=
  CartesianBridge.toVector 1 (fun coordinate => (weights qoi cell coordinate : ℝ))

/-- The L² dual field used in the output has the original constant weight
on each triangle, with equality for the restricted spatial measure. -/
theorem output_weight_on_cell (qoi : EnergyDual) (cell : Fin 2) :
    (piecewise (weights qoi) : Point → Vector) =ᵐ[volume.restrict (mesh.cell cell).domain]
      fun _ => weightVector qoi cell := by
  filter_upwards [
    ae_mono (cell_measure_le cell) (piecewise_ae (weights qoi)),
    mesh.field_ae_cell (fun i _ j => (weights qoi i j : ℝ)) cell] with point represented weight
  change _ = weightVector qoi cell
  rw [represented]
  exact congrArg (CartesianBridge.toVector 1) weight

def cellContribution (qoi : EnergyDual) (state : Space) (cell : Fin 2) : ℝ :=
  ∫ point in (mesh.cell cell).domain,
    ⟪weightVector qoi cell, (gradients state : Point → Vector) point⟫_ℝ

/-- Pull the scalar output density back through the selected cell map. The
physical gradient in the pairing is evaluated at the mapped point. -/
def referenceContribution (qoi : EnergyDual) (state : Space) (cell : Fin 2)
    (map : Point → Point) : ℝ :=
  ∫ point in reference 2,
    ⟪weightVector qoi cell, (gradients state : Point → Vector) (map point)⟫_ℝ

theorem cellContribution_reference (qoi : EnergyDual) (state : Space) (cell : Fin 2) :
    cellContribution qoi state cell = referenceContribution qoi state cell (mesh.cell cell).map := by
  unfold cellContribution referenceContribution
  rw [(mesh.cell cell).integral_change, E2ETwoCellBalance.jacobian_one, one_mul]

/-- The reference direction whose image is the original output weight. -/
def referenceWeight (qoi : EnergyDual) (cell : Fin 2) : Point :=
  (mesh.cell cell).linear.symm (fun i => (weights qoi cell i : ℝ))

theorem referenceWeight_image (qoi : EnergyDual) (cell : Fin 2) :
    (mesh.cell cell).edge.mulVec (referenceWeight qoi cell) = fun i => (weights qoi cell i : ℝ) := by
  rw [← (mesh.cell cell).linear_apply]
  exact (mesh.cell cell).linear.apply_symm_apply _

/-- Pair the reference direction with the pulled-back weak gradient covector. -/
def referenceCovectorContribution (qoi : EnergyDual) (state : Space) (cell : Fin 2)
    (map : Point → Point) : ℝ :=
  ∫ point in reference 2,
    dotProduct (referenceWeight qoi cell)
      ((mesh.cell cell).edge.transpose.mulVec fun i => (gradients state : Point → Vector) (map point) i)

theorem referenceContribution_eq_covector (qoi : EnergyDual) (state : Space) (cell : Fin 2)
    (map : Point → Point) :
    referenceContribution qoi state cell map = referenceCovectorContribution qoi state cell map := by
  unfold referenceContribution referenceCovectorContribution
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro point
  dsimp only
  rw [referenceWeight, (mesh.cell cell).pullback_pairing]
  simp [weightVector, PiLp.inner_apply, CartesianBridge.toVector_apply, RCLike.inner_apply,
    dotProduct, mul_comm]

/-- The continuum output uses the signed offset and a sum of integrals
pairing the original cell weights with the actual weak gradient. -/
theorem output_eq_cell_integrals (qoi : EnergyDual) (state : Space) :
    output qoi state = (qoi.offset : ℝ) + ∑ cell : Fin 2, cellContribution qoi state cell := by
  let integrand := fun point : Point =>
    ⟪(piecewise (weights qoi) : Point → Vector) point, (gradients state : Point → Vector) point⟫_ℝ
  have integrable (cell : Fin 2) : IntegrableOn integrand (mesh.cell cell).domain :=
    (L2.integrable_inner (piecewise (weights qoi)) (gradients state)).mono_measure (cell_measure_le cell)
  have measured : MixedSquareProblem.measure = volume.restrict mesh.domain := by
    rw [MixedSquareProblem.measure, E2ETwoCellBalance.domain_eq_square]
  rw [output, L2.inner_def]
  congr 1
  calc
    _ = ∫ point, integrand point ∂volume.restrict mesh.domain :=
      congrArg (fun μ : Measure Point => ∫ point, integrand point ∂μ) measured
    _ = _ := mesh.integral_sum integrand integrable
    _ = _ := by
      apply Finset.sum_congr rfl
      intro cell _
      apply integral_congr_ae
      filter_upwards [output_weight_on_cell qoi cell] with point exactWeight
      change ⟪(piecewise (weights qoi) : Point → Vector) point, (gradients state : Point → Vector) point⟫_ℝ =
        ⟪weightVector qoi cell, (gradients state : Point → Vector) point⟫_ℝ
      rw [exactWeight]

def OutputConditions (packet : Packet) (lower upper : ℚ) : Prop :=
  match packet.qoi with
  | none => False
  | some qoi =>
    qoi.offset + pairMoment (weights qoi) (MixedSquareP1.cellGradient packet) = qoiCenter packet ∧
    pairMoment (weights qoi) (weights qoi) = dualNormSquared packet ∧
    lower = qoiCenter packet - qoi.outputRadius ∧ upper = qoiCenter packet + qoi.outputRadius

instance (packet : Packet) (lower upper : ℚ) : Decidable (OutputConditions packet lower upper) := by
  unfold OutputConditions
  split <;> infer_instance

def Enclosure (packet : Packet) (lower upper : ℚ) : Prop :=
  match packet.qoi with
  | none => False
  | some qoi =>
    let exactState := (problem (source packet)).value (weak_solution_exists (source packet))
    (lower : ℝ) ≤ output qoi exactState ∧ output qoi exactState ≤ (upper : ℝ)

theorem continuous_qoi_enclosure (packet : Packet) {lower upper : ℚ}
    (trialAgreement : MixedSquareP1.GradientConditions packet)
    (finite : FiniteValid packet) (energy : MixedSquareP1.EnergyEnclosure packet)
    (computed : OutputConditions packet lower upper) : Enclosure packet lower upper := by
  cases selected : packet.qoi with
  | none => simpa [OutputConditions,Enclosure,selected] using computed
  | some qoi =>
    unfold OutputConditions at computed
    rw [selected] at computed
    obtain ⟨center,normMoment,publishedLower,publishedUpper⟩ := computed
    have valid := finite.2.2.2
    unfold QoiValid at valid
    rw [selected] at valid
    obtain ⟨_,nonnegativeDual,_,normBudget,radiusBudget⟩ := valid
    let dual := piecewise (weights qoi)
    let solution := (problem (source packet)).value (weak_solution_exists (source packet))
    have trialGradient : gradients (MixedSquareP1.trial packet) = piecewise (MixedSquareP1.cellGradient packet) :=
      Lp.ext ((MixedSquareP1.trial_gradient packet trialAgreement).trans (piecewise_ae _).symm)
    have trialOutput : output qoi (MixedSquareP1.trial packet) = (qoiCenter packet : ℝ) := by
      rw [output,trialGradient,piecewise_pairing]
      exact_mod_cast center
    have dualNonnegative : 0 ≤ (qoi.dualBound : ℝ) := by exact_mod_cast nonnegativeDual
    have dualBound : ‖dual‖ ≤ (qoi.dualBound : ℝ) := by
      apply (sq_le_sq₀ (norm_nonneg _) dualNonnegative).mp
      dsimp [dual]
      rw [← real_inner_self_eq_norm_sq,piecewise_pairing,normMoment]
      exact_mod_cast normBudget
    have difference : output qoi solution - output qoi (MixedSquareP1.trial packet) =
        ⟪dual,gradients (solution-MixedSquareP1.trial packet)⟫_ℝ := by
      simp only [output,dual,map_sub,inner_sub_right]
      ring
    have error : |output qoi solution-(qoiCenter packet : ℝ)| ≤ (qoi.outputRadius : ℝ) := by
      rw [← trialOutput,difference]
      calc
        _ ≤ ‖dual‖*‖gradients (solution-MixedSquareP1.trial packet)‖ := abs_real_inner_le_norm _ _
        _ ≤ (qoi.dualBound : ℝ)*(packet.energyRadius : ℝ) :=
          mul_le_mul dualBound energy (norm_nonneg _) dualNonnegative
        _ ≤ _ := by exact_mod_cast radiusBudget
    have sides := abs_le.mp error
    unfold Enclosure
    rw [selected]
    change (lower : ℝ) ≤ output qoi solution ∧ output qoi solution ≤ (upper : ℝ)
    rw [publishedLower,publishedUpper,Rat.cast_sub,Rat.cast_add]
    constructor <;> linarith [sides.1,sides.2]

/-- Correct the conforming trial's output by testing its primal residual
against an adjoint trial for the same output. -/
def correctedOutput (packet : Packet) (qoi : EnergyDual) (trial adjoint : Space) : ℝ :=
  output qoi trial +
    ((problem (source packet)).load adjoint - ⟪gradients trial, gradients adjoint⟫_ℝ)

/-- An equilibrated adjoint residual bounds the error of the corrected
output by the product of the original primal and adjoint energy bounds. -/
theorem corrected_output_enclosure (packet : Packet) (qoi : EnergyDual)
    (selected : packet.qoi = some qoi) {lower upper : ℚ}
    (trial adjoint : Space) (fluxCorrection : Gradients) {primalRadius adjointRadius : ℝ}
    (equilibrated : ∀ test : Space, ⟪fluxCorrection, gradients test⟫_ℝ = 0)
    (primalBound :
      ‖gradients ((problem (source packet)).value (weak_solution_exists (source packet)) - trial)‖ ≤
        primalRadius)
    (adjointBound : ‖piecewise (weights qoi) - gradients adjoint - fluxCorrection‖ ≤ adjointRadius)
    (lowerBound : (lower : ℝ) ≤ correctedOutput packet qoi trial adjoint - primalRadius * adjointRadius)
    (upperBound : correctedOutput packet qoi trial adjoint + primalRadius * adjointRadius ≤ (upper : ℝ)) :
    Enclosure packet lower upper := by
  let solution := (problem (source packet)).value (weak_solution_exists (source packet))
  let error := gradients (solution - trial)
  let defect := piecewise (weights qoi) - gradients adjoint - fluxCorrection
  have weak : ⟪gradients solution, gradients adjoint⟫_ℝ = (problem (source packet)).load adjoint :=
    (problem (source packet)).value_spec (weak_solution_exists (source packet)) adjoint
  have difference : output qoi solution - correctedOutput packet qoi trial adjoint =
      ⟪defect, error⟫_ℝ := by
    have vanishes := equilibrated (solution - trial)
    simp only [correctedOutput, output, defect, inner_sub_left, ← weak]
    have symmetry : ⟪gradients adjoint, error⟫_ℝ = ⟪error, gradients adjoint⟫_ℝ :=
      real_inner_comm _ _
    rw [symmetry]
    change ⟪fluxCorrection, error⟫_ℝ = 0 at vanishes
    rw [vanishes]
    simp only [error, map_sub, inner_sub_right, inner_sub_left]
    ring
  have radius : |output qoi solution - correctedOutput packet qoi trial adjoint| ≤
      primalRadius * adjointRadius := by
    rw [difference]
    have primalNonnegative : 0 ≤ primalRadius := (norm_nonneg _).trans primalBound
    calc
      _ ≤ ‖defect‖ * ‖error‖ := abs_real_inner_le_norm _ _
      _ ≤ adjointRadius * primalRadius :=
        mul_le_mul adjointBound primalBound (norm_nonneg _) ((norm_nonneg _).trans adjointBound)
      _ = _ := mul_comm _ _
  have sides := abs_le.mp radius
  unfold Enclosure
  rw [selected]
  change (lower : ℝ) ≤ output qoi solution ∧ output qoi solution ≤ (upper : ℝ)
  constructor <;> linarith [sides.1, sides.2]

/-- Reuse the two-cell equilibrium checks for a refined primal flux and
an adjoint correction. The continuum statement keeps the original load
and output, while the adjoint correction has zero load. -/
theorem corrected_packet_enclosure (packet primal correction : Packet) (qoi : EnergyDual)
    (selected : packet.qoi = some qoi) {lower upper : ℚ}
    (trial adjoint : Space) {primalRadius adjointRadius : ℝ}
    (primalChecked : E2ETwoCellBalance.Conditions primal)
    (correctionChecked : E2ETwoCellBalance.Conditions correction)
    (sameLoad : source primal = source packet)
    (noLoad : source correction = 0)
    (primalBound : ‖flux primal - gradients trial‖ ≤ primalRadius)
    (adjointBound : ‖piecewise (weights qoi) - gradients adjoint - flux correction‖ ≤ adjointRadius)
    (lowerBound : (lower : ℝ) ≤ correctedOutput packet qoi trial adjoint - primalRadius * adjointRadius)
    (upperBound : correctedOutput packet qoi trial adjoint + primalRadius * adjointRadius ≤ (upper : ℝ)) :
    Enclosure packet lower upper := by
  have energy := packet_energy_error primal primalChecked trial
  rw [sameLoad] at energy
  apply corrected_output_enclosure packet qoi selected trial adjoint (flux correction) _
    (energy.trans primalBound) adjointBound lowerBound upperBound
  intro test
  have pairing := congrArg (fun f : Space →L[ℝ] ℝ => f test) (packet_equilibrium correction correctionChecked)
  change ⟪flux correction, gradients test⟫_ℝ = ⟪source correction, values test⟫_ℝ at pairing
  simpa [noLoad] using pairing

#print axioms piecewise_pairing
#print axioms continuous_qoi_enclosure
#print axioms corrected_output_enclosure
#print axioms corrected_packet_enclosure

end
end GeoLean.FEM.MixedSquareQoI
