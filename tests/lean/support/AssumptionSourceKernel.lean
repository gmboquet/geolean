import AssumptionBundleSyntax
import GeoLean.Wire.Scientific.Methods.AssumptionReceipt

namespace GeoLean.AssumptionKernel

open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Roots GeoLean.Scientific.Methods

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

-- GRAPH_INPUT

private theorem decodedGraph : Graph.decodePacket (Canonical.normalizeFast packetValue) = some graph := by rfl

theorem exactGraph : Graph.decodePacketBytes originalBytes packetLimits = .ok graph := by
  unfold Graph.decodePacketBytes
  rw [← exactOriginalBytes, decodedValue]
  change (match Graph.decodePacket (Canonical.normalizeFast packetValue) with
    | none => Except.error Graph.EnvelopeError.shape
    | some p => Except.ok p) = Except.ok graph
  rw [decodedGraph]

-- RECEIPT_INPUTS

private def replay (index : Nat) (root : Graph.Ref) (receipt : String) : Bool :=
  ((SelectedSource.fromDecoded graph exactGraph ⟨index, root⟩ inventory 32).toOption.bind
    (fun source => certifyAssumptionReceiptFromSource source receipt.toUTF8.data.toList
      {bytes := 4096, depth := 16, nodes := 128} 32 approval)).isSome

private def selection (index : Nat) (root : Graph.Ref) : Bool :=
  ((SelectedSource.fromDecoded graph exactGraph ⟨index, root⟩ inventory 32).toOption.bind
    (fun source => readSelectedCertificateFromSource source 32)).isSome

-- RECEIPT_CHECKS

private def unique : Graph.UniqueEntries graph.objects := by decide +kernel

private def conditionalRef : TypedRef "certificate" := ⟨
  ⟨"sha256:f29184d4fe0f013af2b66cc925405d443da297b07c662cd5ce8fa0140f4f52cd", "certificate", "0.2"⟩,
  by decide +kernel, rfl⟩

private def conditionalView := readCertificate 8 graph.objects approval conditionalRef

theorem exactConditionalView : conditionalView.isSome = true := by decide +kernel

private def checkedView := conditionalView.get exactConditionalView

theorem checkedConditionalMethod : (certifyMethod 8 unique checkedView).isSome = true := by decide +kernel

theorem checkedConditionalNode :
    (buildInferenceWith certifyMethod 8 (unique := unique) (fun _ => none) checkedView).isSome = true :=
  by decide +kernel

#print axioms exactGraph
#print axioms exactConditionalView
#print axioms checkedConditionalMethod
#print axioms checkedConditionalNode

end GeoLean.AssumptionKernel
