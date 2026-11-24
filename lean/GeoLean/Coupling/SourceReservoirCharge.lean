import GeoLean.General.ScientificTypes

/-! The geological checkpoint budget for one retained history coordinate.
The adopter supplies the original byte correspondence and the conversion
fractions justified by the selected maturity and migration model. -/
namespace GeoLean.Coupling.SourceReservoirCharge

open GeoLean.General

structure Support where
  request : SourceIndex
  timeGeology : SourceIndex
  protocol : SourceIndex
  chronology : SourceIndex
  supply : SourceIndex
  heat : SourceIndex
  law : SourceIndex
  reservoirInput : SourceIndex
  extractionInput : SourceIndex
  history : String
  calibrationCell : Nat
  parameters : ℚ × ℚ
  deriving DecidableEq

structure Ages where
  depositionAge : ℚ
  trapAge : ℚ
  sealAge : ℚ
  chargeAge : ℚ
  checkpointAge : ℚ
  deriving DecidableEq

/-- Ages use years before the common reference, so old events have larger values. -/
def Ages.Ordered (ages : Ages) : Prop :=
  ages.checkpointAge ≤ ages.chargeAge ∧ ages.chargeAge ≤ ages.trapAge ∧ ages.trapAge ≤ ages.depositionAge ∧
    ages.chargeAge ≤ ages.sealAge ∧ ages.sealAge ≤ ages.depositionAge

instance (ages : Ages) : Decidable ages.Ordered := by
  unfold Ages.Ordered
  infer_instance

structure Component where
  share : ℚ
  converted : ℚ
  expelled : ℚ
  migrationSurvival : ℚ
  trapCapture : ℚ
  carryOver : ℚ
  capacity : ℚ
  deriving DecidableEq

def Component.Valid (law : Component) : Prop :=
  (0 ≤ law.share ∧ law.share ≤ 1) ∧ (0 ≤ law.converted ∧ law.converted ≤ 1) ∧
    (0 ≤ law.expelled ∧ law.expelled ≤ 1) ∧
    (0 ≤ law.migrationSurvival ∧ law.migrationSurvival ≤ 1) ∧
    (0 ≤ law.trapCapture ∧ law.trapCapture ≤ 1) ∧
    (0 ≤ law.carryOver ∧ law.carryOver ≤ 1) ∧ 0 ≤ law.capacity

instance (law : Component) : Decidable law.Valid := by
  unfold Component.Valid
  infer_instance

structure Charge where
  generated : ℚ
  remainingSource : ℚ
  unexpelled : ℚ
  migrationLoss : ℚ
  bypassed : ℚ
  spilled : ℚ
  escaped : ℚ
  retained : ℚ

def Component.charge (law : Component) (sourceCarbon : ℚ) : Charge :=
  let potential := sourceCarbon * law.share
  let generated := potential * law.converted
  let expelled := generated * law.expelled
  let delivered := expelled * law.migrationSurvival
  let captured := delivered * law.trapCapture
  let atCharge := min captured law.capacity
  { generated := generated
    remainingSource := potential * (1 - law.converted)
    unexpelled := generated * (1 - law.expelled)
    migrationLoss := expelled * (1 - law.migrationSurvival)
    bypassed := delivered * (1 - law.trapCapture)
    spilled := max 0 (captured - law.capacity)
    escaped := atCharge * (1 - law.carryOver)
    retained := atCharge * law.carryOver }

def Charge.losses (result : Charge) : ℚ :=
  result.unexpelled + result.migrationLoss + result.bypassed + result.spilled + result.escaped

private theorem capture_split (captured capacity : ℚ) :
    min captured capacity + max 0 (captured - capacity) = captured := by
  by_cases bound : captured ≤ capacity
  · rw [min_eq_left bound, max_eq_left (sub_nonpos.mpr bound), add_zero]
  · have order := le_of_lt (lt_of_not_ge bound)
    rw [min_eq_right order, max_eq_right (sub_nonneg.mpr order)]
    ring

theorem Component.generated_conserves (law : Component) (sourceCarbon : ℚ) :
    (law.charge sourceCarbon).generated =
      (law.charge sourceCarbon).retained + (law.charge sourceCarbon).losses := by
  have capacity := capture_split
    (sourceCarbon * law.share * law.converted * law.expelled * law.migrationSurvival * law.trapCapture)
    law.capacity
  simp only [charge, Charge.losses]
  linear_combination -capacity

theorem Component.source_conserves (law : Component) (sourceCarbon : ℚ) :
    (law.charge sourceCarbon).remainingSource + (law.charge sourceCarbon).retained +
      (law.charge sourceCarbon).losses = sourceCarbon * law.share := by
  rw [add_assoc, ← law.generated_conserves]
  simp only [charge]
  ring

/-- Intersect the sum of exclusive losses with the generated-minus-retained
budget at the same retained history coordinate. -/
theorem Component.losses_in_intersection (law : Component) (sourceCarbon : ℚ)
    (lossLo lossHi genLo genHi retainedLo retainedHi : ℚ)
    (loss : lossLo ≤ (law.charge sourceCarbon).losses ∧ (law.charge sourceCarbon).losses ≤ lossHi)
    (gen : genLo ≤ (law.charge sourceCarbon).generated ∧ (law.charge sourceCarbon).generated ≤ genHi)
    (retained : retainedLo ≤ (law.charge sourceCarbon).retained ∧
      (law.charge sourceCarbon).retained ≤ retainedHi) :
    max lossLo (genLo - retainedHi) ≤ (law.charge sourceCarbon).losses ∧
      (law.charge sourceCarbon).losses ≤ min lossHi (genHi - retainedLo) := by
  have balance := law.generated_conserves sourceCarbon
  exact ⟨max_le loss.1 (by linarith [gen.1, retained.2]),
    le_min loss.2 (by linarith [gen.2, retained.1])⟩

structure Selection where
  support : Support
  ages : Ages
  sourceCarbon : ℚ
  oil : Component
  gas : Component
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  selected.ages.Ordered ∧ 0 ≤ selected.sourceCarbon ∧
    selected.oil.Valid ∧ selected.gas.Valid ∧ selected.oil.share + selected.gas.share ≤ 1

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

structure Checked (selected received : Selection) : Type where
  original : received = selected
  valid : selected.Valid

def check (selected received : Selection) : Option (Checked selected received) :=
  if valid : received = selected ∧ selected.Valid then some ⟨valid.1, valid.2⟩ else none

theorem check_accepts (selected received : Selection) :
    (check selected received).isSome = true ↔ received = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

def Selection.unallocated (selected : Selection) : ℚ :=
  selected.sourceCarbon * (1 - selected.oil.share - selected.gas.share)

theorem Checked.closes_source_budget {selected received : Selection} (checked : Checked selected received) :
    received.support = selected.support ∧ received.ages = selected.ages ∧
    0 ≤ selected.unallocated ∧
    let oil := selected.oil.charge selected.sourceCarbon
    let gas := selected.gas.charge selected.sourceCarbon
    selected.unallocated + (oil.remainingSource + oil.retained + oil.losses) +
      (gas.remainingSource + gas.retained + gas.losses) = selected.sourceCarbon := by
  refine ⟨congrArg Selection.support checked.original, congrArg Selection.ages checked.original, ?_, ?_⟩
  · exact mul_nonneg checked.valid.2.1 (by linarith [checked.valid.2.2.2.2])
  · dsimp only
    rw [selected.oil.source_conserves, selected.gas.source_conserves]
    unfold Selection.unallocated
    ring

#print axioms Component.generated_conserves
#print axioms Component.source_conserves
#print axioms Component.losses_in_intersection
#print axioms check_accepts
#print axioms Checked.closes_source_budget

end GeoLean.Coupling.SourceReservoirCharge
