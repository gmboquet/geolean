import GeoLean.General.ScientificTypes

/-! Conditional finite-volume component and energy accounting for a selected
Oil R01 window. The adopted constitutive model supplies phase transfers and the
enthalpy and internal-energy reference. -/
namespace GeoLean.Oil.R01.ThermalCompositionalBalance

open GeoLean.General (SourceIndex)
open scoped BigOperators

structure Scope where
  model : SourceIndex
  equations : SourceIndex
  mesh : SourceIndex
  thermalReference : SourceIndex
  wellControls : SourceIndex
  sourceCell : String
  receiverCell : String
  startSeconds : ℚ
  endSeconds : ℚ
  deriving DecidableEq

def Scope.Valid (scope : Scope) : Prop :=
  scope.sourceCell ≠ "" ∧ scope.receiverCell ≠ "" ∧ scope.sourceCell ≠ scope.receiverCell ∧
    scope.startSeconds < scope.endSeconds

instance (scope : Scope) : Decidable scope.Valid := by
  unfold Scope.Valid
  infer_instance

structure Stream (components : Nat) where
  moles : ℚ
  moleFraction : Fin components → ℚ
  molarEnthalpy : ℚ

def Stream.Valid {components : Nat} (stream : Stream components) : Prop :=
  0 ≤ stream.moles ∧ (∑ component, stream.moleFraction component) = 1 ∧
    ∀ component, 0 ≤ stream.moleFraction component

instance {components : Nat} (stream : Stream components) : Decidable stream.Valid := by
  unfold Stream.Valid
  infer_instance

def Stream.component {components : Nat} (stream : Stream components) (component : Fin components) : ℚ :=
  stream.moles * stream.moleFraction component

abbrev Packet (phases components : Nat) := Fin phases → Stream components

def Packet.Valid {phases components : Nat} (packet : Packet phases components) : Prop :=
  ∀ phase, (packet phase).Valid

instance {phases components : Nat} (packet : Packet phases components) : Decidable (Packet.Valid packet) := by
  unfold Packet.Valid
  infer_instance

def Packet.moles {phases components : Nat} (packet : Packet phases components) : ℚ :=
  ∑ phase, (packet phase).moles

def Packet.component {phases components : Nat} (packet : Packet phases components)
    (component : Fin components) : ℚ :=
  ∑ phase, (packet phase).component component

def Packet.energy {phases components : Nat} (packet : Packet phases components) : ℚ :=
  ∑ phase, (packet phase).moles * (packet phase).molarEnthalpy

theorem Packet.components_sum_to_moles {phases components : Nat} (packet : Packet phases components)
    (valid : Packet.Valid packet) :
    (∑ component, Packet.component packet component) = Packet.moles packet := by
  unfold Packet.component Packet.moles
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro phase _
  simp only [Stream.component, ← Finset.mul_sum, (valid phase).2.1, mul_one]

structure Stock (components : Nat) where
  moles : Fin components → ℚ
  energy : ℚ

def Stock.Valid {components : Nat} (stock : Stock components) : Prop :=
  ∀ component, 0 ≤ stock.moles component

instance {components : Nat} (stock : Stock components) : Decidable stock.Valid := by
  unfold Stock.Valid
  infer_instance

structure Cell (components : Nat) where
  opening : Stock components
  closing : Stock components
  externalHeat : ℚ

structure Window (phases components : Nat) where
  scope : Scope
  source : Cell components
  receiver : Cell components
  injection : Packet phases components
  internalTransfer : Packet phases components
  production : Packet phases components
  conductedHeat : ℚ

def Window.InputsValid {phases components : Nat} (window : Window phases components) : Prop :=
  0 < phases ∧ 0 < components ∧ window.scope.Valid ∧
    window.source.opening.Valid ∧ window.source.closing.Valid ∧
    window.receiver.opening.Valid ∧ window.receiver.closing.Valid ∧
    Packet.Valid window.injection ∧ Packet.Valid window.internalTransfer ∧ Packet.Valid window.production

instance {phases components : Nat} (window : Window phases components) : Decidable window.InputsValid := by
  unfold Window.InputsValid
  infer_instance

def Window.sourceComponent {phases components : Nat} (window : Window phases components)
    (component : Fin components) : ℚ :=
  window.source.opening.moles component + Packet.component window.injection component -
    Packet.component window.internalTransfer component - window.source.closing.moles component

def Window.receiverComponent {phases components : Nat} (window : Window phases components)
    (component : Fin components) : ℚ :=
  window.receiver.opening.moles component + Packet.component window.internalTransfer component -
    Packet.component window.production component - window.receiver.closing.moles component

def Window.domainComponent {phases components : Nat} (window : Window phases components)
    (component : Fin components) : ℚ :=
  window.source.opening.moles component + window.receiver.opening.moles component +
    Packet.component window.injection component - Packet.component window.production component -
    window.source.closing.moles component - window.receiver.closing.moles component

def Window.sourceEnergy {phases components : Nat} (window : Window phases components) : ℚ :=
  window.source.opening.energy + Packet.energy window.injection + window.source.externalHeat -
    Packet.energy window.internalTransfer - window.conductedHeat - window.source.closing.energy

def Window.receiverEnergy {phases components : Nat} (window : Window phases components) : ℚ :=
  window.receiver.opening.energy + Packet.energy window.internalTransfer + window.conductedHeat +
    window.receiver.externalHeat - Packet.energy window.production - window.receiver.closing.energy

def Window.domainEnergy {phases components : Nat} (window : Window phases components) : ℚ :=
  window.source.opening.energy + window.receiver.opening.energy + Packet.energy window.injection +
    window.source.externalHeat + window.receiver.externalHeat - Packet.energy window.production -
    window.source.closing.energy - window.receiver.closing.energy

theorem Window.component_residuals_sum {phases components : Nat} (window : Window phases components)
    (component : Fin components) :
    window.sourceComponent component + window.receiverComponent component = window.domainComponent component := by
  unfold sourceComponent receiverComponent domainComponent
  ring

theorem Window.energy_residuals_sum {phases components : Nat} (window : Window phases components) :
    window.sourceEnergy + window.receiverEnergy = window.domainEnergy := by
  unfold sourceEnergy receiverEnergy domainEnergy
  ring

def Window.ComponentsClose {phases components : Nat} (window : Window phases components) : Prop :=
  ∀ component, window.sourceComponent component = 0 ∧ window.receiverComponent component = 0

instance {phases components : Nat} (window : Window phases components) : Decidable window.ComponentsClose := by
  unfold Window.ComponentsClose
  infer_instance

def Window.EnergyCloses {phases components : Nat} (window : Window phases components) : Prop :=
  window.sourceEnergy = 0 ∧ window.receiverEnergy = 0

instance {phases components : Nat} (window : Window phases components) : Decidable window.EnergyCloses := by
  unfold Window.EnergyCloses
  infer_instance

structure Checked {phases components : Nat} (selected : Scope) (window : Window phases components) : Type where
  exactScope : window.scope = selected
  valid : window.InputsValid
  componentsClose : window.ComponentsClose
  energyCloses : window.EnergyCloses

inductive Refusal where
  | scopeMismatch
  | invalidInputs
  | componentBalance
  | energyBalance
  deriving DecidableEq, Repr

def check {phases components : Nat} (selected : Scope) (window : Window phases components) :
    Except Refusal (Checked selected window) := do
  let .isTrue exactScope := inferInstanceAs (Decidable (window.scope = selected)) | throw .scopeMismatch
  let .isTrue valid := inferInstanceAs (Decidable window.InputsValid) | throw .invalidInputs
  let .isTrue componentsClose := inferInstanceAs (Decidable window.ComponentsClose) | throw .componentBalance
  let .isTrue energyCloses := inferInstanceAs (Decidable window.EnergyCloses) | throw .energyBalance
  return ⟨exactScope, valid, componentsClose, energyCloses⟩

theorem Checked.exact_balance {phases components : Nat} {selected : Scope} {window : Window phases components}
    (checked : Checked selected window) :
    window.scope = selected ∧ (∀ component, window.domainComponent component = 0) ∧ window.domainEnergy = 0 := by
  refine ⟨checked.exactScope, ?_, ?_⟩
  · intro component
    obtain ⟨source, receiver⟩ := checked.componentsClose component
    rw [← window.component_residuals_sum component, source, receiver, add_zero]
  · obtain ⟨source, receiver⟩ := checked.energyCloses
    rw [← window.energy_residuals_sum, source, receiver, add_zero]

#print axioms Packet.components_sum_to_moles
#print axioms Window.component_residuals_sum
#print axioms Window.energy_residuals_sum
#print axioms Checked.exact_balance

end GeoLean.Oil.R01.ThermalCompositionalBalance
