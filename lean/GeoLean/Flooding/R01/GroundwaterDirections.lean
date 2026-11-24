import GeoLean.General.ScientificTypes
import GeoLean.Validation.SharedSystematicConsistency

/-! Directional groundwater accounting for one R01 interface and period.
The caller supplies the support and the gross bands from the admitted
groundwater reconstruction and from the measured coupled budget ledger. -/

namespace GeoLean.Flooding.R01.GroundwaterDirections

open GeoLean.General (SourceIndex)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open Set

structure Period where
  registration : SourceIndex
  interfaceName : String
  groundwaterSupport : String
  receivingSupport : String
  window : Band
  deriving DecidableEq

def Period.Valid (period : Period) : Prop :=
  period.interfaceName ≠ "" ∧ period.groundwaterSupport ≠ "" ∧ period.receivingSupport ≠ "" ∧
    period.groundwaterSupport ≠ period.receivingSupport ∧ period.window.1 < period.window.2

instance (period : Period) : Decidable period.Valid := by
  unfold Period.Valid
  infer_instance

structure Gross where
  intoReceiver : Band
  outOfReceiver : Band
  deriving DecidableEq

def Gross.Valid (gross : Gross) : Prop :=
  0 ≤ gross.intoReceiver.1 ∧ gross.intoReceiver.1 ≤ gross.intoReceiver.2 ∧
    0 ≤ gross.outOfReceiver.1 ∧ gross.outOfReceiver.1 ≤ gross.outOfReceiver.2

instance (gross : Gross) : Decidable gross.Valid := by
  unfold Gross.Valid
  infer_instance

def Gross.receiver (gross : Gross) : Band :=
  (gross.intoReceiver.1 - gross.outOfReceiver.2, gross.intoReceiver.2 - gross.outOfReceiver.1)

def Gross.donor (gross : Gross) : Band :=
  (-gross.receiver.2, -gross.receiver.1)

structure Entry where
  period : Period
  gross : Gross

structure Checked (selected ledger : Entry) : Type where
  samePeriod : ledger.period = selected.period
  sameGross : ledger.gross = selected.gross
  validPeriod : selected.period.Valid
  validGross : selected.gross.Valid

inductive Refusal where
  | periodMismatch
  | grossMismatch
  | invalidPeriod
  | invalidGross
  deriving DecidableEq, Repr

def check (selected ledger : Entry) : Except Refusal (Checked selected ledger) := do
  let .isTrue samePeriod := inferInstanceAs (Decidable (ledger.period = selected.period))
    | throw .periodMismatch
  let .isTrue sameGross := inferInstanceAs (Decidable (ledger.gross = selected.gross))
    | throw .grossMismatch
  let .isTrue validPeriod := inferInstanceAs (Decidable selected.period.Valid)
    | throw .invalidPeriod
  let .isTrue validGross := inferInstanceAs (Decidable selected.gross.Valid)
    | throw .invalidGross
  return ⟨samePeriod, sameGross, validPeriod, validGross⟩

theorem Checked.exact_gross_directions {selected ledger : Entry} (checked : Checked selected ledger) :
    ledger.period = selected.period ∧ ledger.gross.intoReceiver = selected.gross.intoReceiver ∧
      ledger.gross.outOfReceiver = selected.gross.outOfReceiver :=
  ⟨checked.samePeriod, congrArg Gross.intoReceiver checked.sameGross,
    congrArg Gross.outOfReceiver checked.sameGross⟩

/-- Realized inward and outward volumes are shared across the two boundaries.
Their interval enclosures can be wide even though their combined contribution is exactly zero. -/
theorem Checked.conserves_realized_internal_transfer {selected ledger : Entry}
    (checked : Checked selected ledger) {incoming outgoing : ℝ}
    (insideIncoming : incoming ∈ realBand selected.gross.intoReceiver)
    (insideOutgoing : outgoing ∈ realBand selected.gross.outOfReceiver) :
    incoming - outgoing ∈ realBand ledger.gross.receiver ∧
      outgoing - incoming ∈ realBand ledger.gross.donor ∧
      (incoming - outgoing) + (outgoing - incoming) = 0 := by
  rw [checked.sameGross]
  refine ⟨?_, ?_, by ring⟩
  · simpa only [realBand, Gross.receiver, mem_Icc, Rat.cast_sub] using
      And.intro (sub_le_sub insideIncoming.1 insideOutgoing.2)
        (sub_le_sub insideIncoming.2 insideOutgoing.1)
  · have lower := sub_le_sub insideOutgoing.1 insideIncoming.2
    have upper := sub_le_sub insideOutgoing.2 insideIncoming.1
    simpa only [realBand, Gross.donor, Gross.receiver, mem_Icc, Rat.cast_neg, Rat.cast_sub, neg_sub] using
      And.intro lower upper

#print axioms Checked.exact_gross_directions
#print axioms Checked.conserves_realized_internal_transfer

end GeoLean.Flooding.R01.GroundwaterDirections
