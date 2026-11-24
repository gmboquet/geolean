import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.Ring

/-! One finite ocean budget on a common mol-carbon basis.
The selected circulation and air-sea exchange are interval-integrated gross
transfers. Internal carbonate precipitation and dissolution exchange dissolved
and solid stocks in one box. The original kinds, flux amounts and field
correspondence are admitted by the caller. -/
namespace GeoLean.Carbon.R02.OceanLedger

structure Scope where
  surfaceBox : String
  deepBox : String
  basis : String
  openingTime : ℚ
  closingTime : ℚ
  deriving DecidableEq, Repr

def Scope.Valid (scope : Scope) : Prop :=
  scope.surfaceBox ≠ scope.deepBox ∧ scope.basis = "mol-carbon-atoms" ∧ scope.openingTime < scope.closingTime

instance (scope : Scope) : Decidable scope.Valid := by
  unfold Scope.Valid
  infer_instance

@[ext]
structure Quantity where
  total : ℚ
  carbon13 : ℚ
  deriving DecidableEq, Repr

instance : Add Quantity := ⟨fun a b => ⟨a.total + b.total, a.carbon13 + b.carbon13⟩⟩
instance : Sub Quantity := ⟨fun a b => ⟨a.total - b.total, a.carbon13 - b.carbon13⟩⟩

@[simp] theorem total_add (a b : Quantity) : (a + b).total = a.total + b.total := rfl
@[simp] theorem carbon13_add (a b : Quantity) : (a + b).carbon13 = a.carbon13 + b.carbon13 := rfl
@[simp] theorem total_sub (a b : Quantity) : (a - b).total = a.total - b.total := rfl
@[simp] theorem carbon13_sub (a b : Quantity) : (a - b).carbon13 = a.carbon13 - b.carbon13 := rfl

def Quantity.Valid (amount : Quantity) : Prop := 0 ≤ amount.carbon13 ∧ amount.carbon13 ≤ amount.total

instance (amount : Quantity) : Decidable amount.Valid := by
  unfold Quantity.Valid
  infer_instance

structure Stock where
  surfaceDissolved : Quantity
  surfaceCarbonate : Quantity
  deepDissolved : Quantity
  deepCarbonate : Quantity
  deriving DecidableEq, Repr

def Stock.Valid (stock : Stock) : Prop :=
  stock.surfaceDissolved.Valid ∧ stock.surfaceCarbonate.Valid ∧
    stock.deepDissolved.Valid ∧ stock.deepCarbonate.Valid

instance (stock : Stock) : Decidable stock.Valid := by
  unfold Stock.Valid
  infer_instance

def Stock.inventory (stock : Stock) : Quantity :=
  stock.surfaceDissolved + stock.surfaceCarbonate + stock.deepDissolved + stock.deepCarbonate

structure Transfer where
  surfaceToDeep : Quantity
  deepToSurface : Quantity
  uptake : Quantity
  release : Quantity
  surfacePrecipitation : Quantity
  surfaceDissolution : Quantity
  deepPrecipitation : Quantity
  deepDissolution : Quantity
  deriving DecidableEq, Repr

def Transfer.Valid (transfer : Transfer) : Prop :=
  transfer.surfaceToDeep.Valid ∧ transfer.deepToSurface.Valid ∧ transfer.uptake.Valid ∧ transfer.release.Valid ∧
    transfer.surfacePrecipitation.Valid ∧ transfer.surfaceDissolution.Valid ∧
    transfer.deepPrecipitation.Valid ∧ transfer.deepDissolution.Valid

instance (transfer : Transfer) : Decidable transfer.Valid := by
  unfold Transfer.Valid
  infer_instance

/-- Each internal directed amount appears once as a donor debit and once as a
receiver credit, on exactly the same carbon and isotope basis. -/
def advance (opening : Stock) (transfer : Transfer) : Stock where
  surfaceDissolved := opening.surfaceDissolved + transfer.deepToSurface - transfer.surfaceToDeep +
    transfer.uptake - transfer.release + transfer.surfaceDissolution - transfer.surfacePrecipitation
  surfaceCarbonate := opening.surfaceCarbonate + transfer.surfacePrecipitation - transfer.surfaceDissolution
  deepDissolved := opening.deepDissolved + transfer.surfaceToDeep - transfer.deepToSurface +
    transfer.deepDissolution - transfer.deepPrecipitation
  deepCarbonate := opening.deepCarbonate + transfer.deepPrecipitation - transfer.deepDissolution

theorem advance_net (opening : Stock) (transfer : Transfer) :
    (advance opening transfer).inventory - opening.inventory = transfer.uptake - transfer.release := by
  apply Quantity.ext <;> simp [Stock.inventory, advance] <;> ring

set_option synthInstance.maxSize 256 in
def accepts (selected submitted : Scope) (opening : Stock) (transfer : Transfer) (closing : Stock) : Bool :=
  decide (submitted = selected ∧ selected.Valid ∧ opening.Valid ∧ transfer.Valid ∧ closing.Valid ∧
    closing = advance opening transfer)

/-- A closing stock is checked locally in every pool and conserves each
constituent globally against exactly the signed air-sea exchange. -/
theorem checkedBudget {selected submitted : Scope} {opening closing : Stock} {transfer : Transfer}
    (accepted : accepts selected submitted opening transfer closing = true) :
    submitted = selected ∧ selected.Valid ∧ opening.Valid ∧ transfer.Valid ∧ closing.Valid ∧
      closing = advance opening transfer ∧
      closing.inventory - opening.inventory = transfer.uptake - transfer.release := by
  have checked := of_decide_eq_true accepted
  obtain ⟨same, support, original, flows, admissible, exactClosing⟩ := checked
  refine ⟨same, support, original, flows, admissible, exactClosing, ?_⟩
  rw [exactClosing]
  exact advance_net opening transfer

/-- Independent directional amount radii enclose the signed net error.
Apply the same result separately to total carbon and carbon-13. -/
theorem external_radius {uptake release referenceUptake referenceRelease uptakeRadius releaseRadius : ℚ}
    (inlet : |uptake - referenceUptake| ≤ uptakeRadius)
    (outlet : |release - referenceRelease| ≤ releaseRadius) :
    |(uptake - release) - (referenceUptake - referenceRelease)| ≤ uptakeRadius + releaseRadius := by
  calc
    _ = |(uptake - referenceUptake) + -(release - referenceRelease)| := by ring_nf
    _ ≤ |uptake - referenceUptake| + |-(release - referenceRelease)| := abs_add_le _ _
    _ ≤ _ := by simpa only [abs_neg] using add_le_add inlet outlet


inductive Channel where
  | totalCarbon
  | carbon13

def Quantity.atChannel (amount : Quantity) : Channel → ℚ
  | .totalCarbon => amount.total
  | .carbon13 => amount.carbon13

@[simp] theorem atChannel_sub (a b : Quantity) (channel : Channel) :
    (a - b).atChannel channel = a.atChannel channel - b.atChannel channel := by
  cases channel <;> rfl

/-- The selected constituent's checked stock change inherits the directional
external error enclosure on the same support. -/
theorem checkedExternalRadius {selected submitted : Scope} {opening closing : Stock} {transfer : Transfer}
    (accepted : accepts selected submitted opening transfer closing = true) (channel : Channel)
    {referenceUptake referenceRelease uptakeRadius releaseRadius : ℚ}
    (inlet : |transfer.uptake.atChannel channel - referenceUptake| ≤ uptakeRadius)
    (outlet : |transfer.release.atChannel channel - referenceRelease| ≤ releaseRadius) :
    |(closing.inventory.atChannel channel - opening.inventory.atChannel channel) -
      (referenceUptake - referenceRelease)| ≤ uptakeRadius + releaseRadius := by
  obtain ⟨_, _, _, _, _, _, budget⟩ := checkedBudget accepted
  have channelBudget := congrArg (fun amount => amount.atChannel channel) budget
  simp only [atChannel_sub] at channelBudget
  rw [channelBudget]
  exact external_radius inlet outlet

end GeoLean.Carbon.R02.OceanLedger
