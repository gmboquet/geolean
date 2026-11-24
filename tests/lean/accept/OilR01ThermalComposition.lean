import GeoLean.Oil.R01.ThermalCompositionalBalance

namespace GeoLean.Oil.R01.ThermalCompositionalBalance.Fixture

private def vector (first second : ℚ) : Fin 2 → ℚ :=
  fun component => if component = 0 then first else second

private def phases (liquid vapour : Stream 2) : Packet 2 2 :=
  fun phase => if phase = 0 then liquid else vapour

private def selected : Scope :=
  ⟨⟨"model", 11⟩, ⟨"equations", 23⟩, ⟨"mesh", 41⟩, ⟨"enthalpy-reference", 97⟩,
    ⟨"well-controls", 19⟩, "source-cell", "receiving-cell", 0, 900⟩

private def baseline : Window 2 2 where
  scope := selected
  source := ⟨⟨vector 10 8, 100⟩, ⟨vector 7 7, 92⟩, 2⟩
  receiver := ⟨⟨vector 6 4, 50⟩, ⟨vector 9 5, 66⟩, 1⟩
  injection := phases ⟨2, vector (1/2) (1/2), 5⟩ ⟨0, vector 1 0, 0⟩
  internalTransfer := phases ⟨4, vector (1/2) (1/2), 3⟩ ⟨2, vector 1 0, 2⟩
  production := phases ⟨1, vector 0 1, 3⟩ ⟨1, vector 1 0, 2⟩
  conductedHeat := 4

private def accepted : Bool :=
  match check selected baseline with
  | .ok _ => true
  | .error _ => false

#guard accepted
#guard decide (Packet.moles baseline.internalTransfer = 6)
#guard decide (Packet.component baseline.internalTransfer 0 = 4)
#guard decide (Packet.component baseline.internalTransfer 1 = 2)
#guard decide (Packet.energy baseline.internalTransfer = 16)
#guard decide (baseline.domainComponent 0 = 0 ∧ baseline.domainComponent 1 = 0 ∧ baseline.domainEnergy = 0)

private def changedComposition : Window 2 2 :=
  { baseline with internalTransfer := fun phase =>
      let stream := baseline.internalTransfer phase
      if phase = 0 then { stream with moleFraction := vector (1/4) (3/4) } else stream }

private def changedConduction : Window 2 2 :=
  { baseline with conductedHeat := 5 }

private def refused (window : Window 2 2) (expected : Refusal) : Bool :=
  match check selected window with
  | .error actual => decide (actual = expected)
  | .ok _ => false

#guard decide (Packet.Valid changedComposition.internalTransfer)
#guard decide (Packet.moles changedComposition.internalTransfer = 6)
#guard decide (Packet.energy changedComposition.internalTransfer = 16)
#guard decide (changedComposition.sourceComponent 0 = 1 ∧ changedComposition.sourceComponent 1 = -1)
#guard decide (changedComposition.receiverComponent 0 = -1 ∧ changedComposition.receiverComponent 1 = 1)
#guard decide (changedComposition.domainComponent 0 = 0 ∧ changedComposition.domainComponent 1 = 0)
#guard refused changedComposition .componentBalance

#guard decide (changedConduction.sourceEnergy = -1 ∧ changedConduction.receiverEnergy = 1)
#guard decide (changedConduction.domainEnergy = 0)
#guard refused changedConduction .energyBalance

end GeoLean.Oil.R01.ThermalCompositionalBalance.Fixture
