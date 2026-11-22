import AssumptionBundleSyntax
import GeoLean.Wire.Scientific.Methods.AssumptionReceipt

namespace GeoLean.AssumptionKernel

open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Claims
  GeoLean.Scientific.Roots GeoLean.Scientific.Methods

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

set_option maxHeartbeats 1000000

private def unique : Graph.UniqueEntries graph.objects := by decide +kernel

private def conditionalRef : TypedRef "certificate" := ⟨
  ⟨"sha256:f29184d4fe0f013af2b66cc925405d443da297b07c662cd5ce8fa0140f4f52cd", "certificate", "0.2"⟩,
  by decide +kernel, rfl⟩

private def conditionalView := readCertificate 8 graph.objects approval conditionalRef

theorem exactConditionalView : conditionalView.isSome = true := by decide +kernel

private def checkedView := conditionalView.get exactConditionalView

theorem checkedConditionalMethod : (certifyMethod 8 unique checkedView).isSome = true := by decide +kernel

private def conditionalNode := buildInferenceWith certifyMethod 8 (unique := unique) (fun _ => none) checkedView

theorem checkedConditionalNode : conditionalNode.isSome = true := by decide +kernel

private def circularRef : TypedRef "certificate" := ⟨
  ⟨"sha256:a670864c8ed8dfaa1663878d70b587fa672323e80c727f62dfaadedb8377dfc3", "certificate", "0.2"⟩,
  by decide +kernel, rfl⟩

private def hypothesisRef : TypedRef "assumption" := ⟨
  ⟨"sha256:bee82b5b190dfd3e3eb91deb334de5e0b2567f52570d150cd667cda234478e61", "assumption", "0.2"⟩,
  by decide +kernel, rfl⟩

private def resolvedHeader := resolveObject graph.objects "certificate" certificateHeaderCodec circularRef

private theorem headerChecked : resolvedHeader.isSome = true := by decide +kernel

private def cutHeader := resolvedHeader.get headerChecked

private def cutWitness := RuleWitness.cut hypothesisRef conditionalRef conditionalRef

theorem circularWitnessExact :
    decodeWitness cutHeader.payload.value.rule cutHeader.payload.value.witness = some cutWitness := rfl

private def resolvedEnvironment := resolveObject graph.objects "environment" environmentCodec cutHeader.payload.value.environment

private theorem environmentChecked : resolvedEnvironment.isSome = true := by decide +kernel

private def cutEnvironment := resolvedEnvironment.get environmentChecked

private theorem cutApproved : approvedEnvironment approval cutEnvironment.payload.value := by decide +kernel

private theorem cutPremises : witnessPremises graph.objects cutWitness = some cutHeader.payload.value.premises := by
  have canonical : canonicalRefs [conditionalRef, conditionalRef] = [conditionalRef] := by simp [canonicalRefs]
  have declared : cutHeader.payload.value.premises = [conditionalRef] := by decide +kernel
  rw [declared]
  exact congrArg some canonical

private theorem sourceConclusionExact : cutHeader.payload.value.conclusion = checkedView.header.payload.value.conclusion :=
  by decide +kernel

private def cutView : CertificateView graph.objects approval circularRef :=
  let witness := decodeWitness_source circularWitnessExact
  ⟨cutHeader, cutWitness, witness.1, witness.2.1, witness.2.2, cutEnvironment, cutApproved,
    cutPremises, cutHeader.payload.value.premises, cutPremises, fun _ member => member,
    sourceConclusionExact.symm ▸ checkedView.conclusion⟩

private def resolvedHypothesis := readAssumption 8 graph.objects hypothesisRef

private theorem hypothesisChecked : resolvedHypothesis.isSome = true := by decide +kernel

private def hypothesis := resolvedHypothesis.get hypothesisChecked

theorem circularHypothesisAdmitted : assumptionAdmissible hypothesis = true := by decide +kernel

private theorem replacementConclusionExact :
    checkedView.header.payload.value.conclusion = hypothesis.object.payload.value.statement := by decide +kernel

private def premise := conditionalNode.get checkedConditionalNode

/-- Reuse the checked conditional derivation on both inputs of the original cut. -/
def circularProof : BuiltProof unique approval circularRef :=
  ⟨_, .cut cutView hypothesisRef hypothesis checkedView checkedView rfl
    sourceConclusionExact replacementConclusionExact premise.2 premise.2⟩

theorem circularConclusionExact : cutHeader.payload.value.conclusion.raw.digest =
    "sha256:ffeb124d69f7662540d2bda363bcd06109aab4e83d26f5e7d2e7a52ce19e9a14" := by decide +kernel

theorem circularSound (world : World) (holds : AssumptionsHold unique circularProof.1 world) :
    certificateClaim unique approval circularRef world := circularProof.2.sound world holds

#print axioms exactGraph
#print axioms exactConditionalView
#print axioms checkedConditionalMethod
#print axioms checkedConditionalNode
#print axioms circularWitnessExact
#print axioms circularHypothesisAdmitted
#print axioms circularProof
#print axioms circularConclusionExact
#print axioms circularSound

end GeoLean.AssumptionKernel
