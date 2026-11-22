import GeoLean.Wire.Scientific.Methods.MethodConstruction

namespace GeoLean.Scientific.Methods

open GeoLean.Wire GeoLean.Scientific.Claims GeoLean.Scientific.Roots

/-- The three public receipt fields backed by the original root proof. The
    assumptions are the canonical active closure computed by the proof DAG. -/
def assumptionReceipt {packet limits selector inventory depth approval}
    (root : ScientificRoot packet limits selector inventory depth approval) : GeoLean.Wire.Value :=
  .object [
    ("assumptions", .array (root.assumptions.map fun ref => .string ref.raw.digest)),
    ("conclusion", .string root.selected.header.payload.value.conclusion.raw.digest),
    ("root", Graph.refValue root.selected.reference.raw)]

structure CheckedAssumptionReceipt (packet receipt : List UInt8) (limits receiptLimits : Limits)
    (selector : Graph.RootSelector) (inventory : Graph.InventoryWitness) (depth : Nat)
    (approval : EnvironmentApproval) where
  root : ScientificRoot packet limits selector inventory depth approval
  value : GeoLean.Wire.Value
  parsed : parseBytes receipt receiptLimits = .ok value
  receipt_exact : Canonical.normalizeFast value = assumptionReceipt root

private def checkReceipt {packet limits selector inventory depth approval}
    (root : ScientificRoot packet limits selector inventory depth approval)
    (receipt : List UInt8) (receiptLimits : Limits) :
    Option (CheckedAssumptionReceipt packet receipt limits receiptLimits selector inventory depth approval) :=
  match parsed : parseBytes receipt receiptLimits with
  | .error _ => none
  | .ok value =>
    if exactReceipt : Canonical.normalizeFast value = assumptionReceipt root then
      some ⟨root, value, parsed, exactReceipt⟩
    else none

/-- Check the public receipt projection against the proof reconstructed from
    the source. Host approval and confirmation of the selected object hashes
    are supplied by the verifier. -/
def certifyAssumptionReceipt (packet receipt : List UInt8) (limits receiptLimits : Limits)
    (selector : Graph.RootSelector) (inventory : Graph.InventoryWitness) (depth fuel : Nat)
    (approval : EnvironmentApproval) :
    Option (CheckedAssumptionReceipt packet receipt limits receiptLimits selector inventory depth approval) := do
  let root ← certifyMethodRoot packet limits selector inventory depth fuel approval
  checkReceipt root receipt receiptLimits

/-- Check the same receipt when source decoding was proved compositionally. -/
def certifyAssumptionReceiptFromSource {packet limits selector inventory depth}
    (source : SelectedSource packet limits selector inventory depth)
    (receipt : List UInt8) (receiptLimits : Limits) (fuel : Nat) (approval : EnvironmentApproval) :
    Option (CheckedAssumptionReceipt packet receipt limits receiptLimits selector inventory depth approval) := do
  let selected ← readSelectedCertificateFromSource source fuel
  let root ← certifySelectedRootInOrder certifyMethod selected fuel approval
  checkReceipt root receipt receiptLimits

theorem CheckedAssumptionReceipt.original {packet receipt limits receiptLimits selector inventory depth approval}
    (checked : CheckedAssumptionReceipt packet receipt limits receiptLimits selector inventory depth approval) :
    Graph.decodePacketBytes packet limits = .ok checked.root.selected.source.view.packet ∧
      checked.root.selected.reference.raw = selector.expected ∧
      Grammar.ByteDocument receipt checked.value ∧ Grammar.Admissible receiptLimits receipt checked.value ∧
      Canonical.normalize checked.value = assumptionReceipt checked.root := by
  have original := scientificRoot_original_bytes checked.root
  obtain ⟨document, admissible⟩ := Grammar.decoder_sound _ _ _ checked.parsed
  exact ⟨original.1, original.2.2.1, document, admissible,
    (Canonical.normalizeFast_eq _).symm.trans checked.receipt_exact⟩

theorem CheckedAssumptionReceipt.sound {packet receipt limits receiptLimits selector inventory depth approval}
    (checked : CheckedAssumptionReceipt packet receipt limits receiptLimits selector inventory depth approval)
    (world : World) (holds : AssumptionsHold checked.root.selected.source.unique checked.root.assumptions world) :
    statementMeaning checked.root.selected.source.unique checked.root.selected.conclusion world :=
  scientificRoot_conclusion checked.root world holds

end GeoLean.Scientific.Methods
