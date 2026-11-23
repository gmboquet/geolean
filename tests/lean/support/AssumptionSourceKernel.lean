import AssumptionBundleSyntax
import GeoLean.Wire.Graph.ConfirmedRoot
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

set_option maxRecDepth 3000
set_option maxHeartbeats 300000

private theorem decodeViewWitness {entries approval reference} (view : CertificateView entries approval reference) :
    decodeWitness view.header.payload.value.rule view.header.payload.value.witness = some view.witness := by
  rw [view.witnessSource, ← view.rule]
  exact decodeWitness_complete view.witness view.witnessValid

private def resolvedConditionalHeader := resolveObject graph.objects "certificate" certificateHeaderCodec conditionalRef
private theorem conditionalHeaderChecked : resolvedConditionalHeader.isSome = true := by decide +kernel
private def conditionalHeader := resolvedConditionalHeader.get conditionalHeaderChecked
private theorem conditionalHeaderBound : checkedView.header = conditionalHeader := boundObject_unique unique _ _

private theorem conditionalWitnessChecked :
    decodeWitness conditionalHeader.payload.value.rule conditionalHeader.payload.value.witness =
      some (.assume hypothesisRef) := rfl
private theorem witnessOfHeader {entries approval reference} (view : CertificateView entries approval reference)
    (header : BoundObject entries "certificate" certificateHeaderCodec reference) (same : view.header = header)
    (witness : RuleWitness) (decoded : decodeWitness header.payload.value.rule header.payload.value.witness = some witness) :
    view.witness = witness := by
  rw [← same] at decoded
  exact Option.some.inj ((decodeViewWitness view).symm.trans decoded)

private theorem conditionalWitness : checkedView.witness = .assume hypothesisRef :=
  @witnessOfHeader graph.objects approval conditionalRef checkedView conditionalHeader conditionalHeaderBound
    (.assume hypothesisRef) conditionalWitnessChecked

private theorem conditionalHeaderEmpty : conditionalHeader.payload.value.premises = [] := rfl
private theorem conditionalDeclared : checkedView.header.payload.value.premises = [] :=
  (congrArg (fun header => header.payload.value.premises) conditionalHeaderBound).trans conditionalHeaderEmpty
private theorem conditionalActive : checkedView.active = [] :=
  Option.some.inj (checkedView.activeSource.symm.trans
    (congrArg (witnessActivePremises graph.objects) conditionalWitness))

private theorem assumeContext (witness : RuleWitness) (reference : TypedRef "assumption")
    (same : witness = .assume reference) : canonicalRefs (witnessAssumptions witness ++ []) = [reference] := by
  subst witness
  simp [witnessAssumptions, canonicalRefs]

private theorem conditionalContext : canonicalRefs (witnessAssumptions checkedView.witness ++ []) = [hypothesisRef] :=
  assumeContext checkedView.witness hypothesisRef conditionalWitness

private def circularSelector : Graph.RootSelector := ⟨2, circularRef.raw⟩
private def circularSource := (SelectedSource.fromDecoded graph exactGraph circularSelector inventory 32).toOption
private theorem circularSourceChecked : circularSource.isSome = true := by decide +kernel
private def source := circularSource.get circularSourceChecked
private theorem sourceGraphExact : source.view.packet = graph :=
  Except.ok.inj ((selectedSource_facts source).1.symm.trans exactGraph)
private theorem checkedDependencyOrder : rootCertificateRefs source.view.order = [conditionalRef, circularRef] :=
  by decide +kernel
private theorem conditionalIsInference : isCut checkedView.witness = false := congrArg isCut conditionalWitness

private def leafProof {entries environment reference} (view : CertificateView entries environment reference)
    (unique : Graph.UniqueEntries entries) (rule : RuleBuilder) (fuel : Nat)
    (checked : (rule fuel unique view).isSome = true)
    (declaredEmpty : view.header.payload.value.premises = []) (activeEmpty : view.active = [])
    (inference : isCut view.witness = false) {assumptions}
    (context : canonicalRefs (witnessAssumptions view.witness ++ []) = assumptions) :
    ProofDAG entries unique environment reference assumptions := by
  have declared : PremiseDAG entries unique environment view.header.payload.value.premises [] :=
    declaredEmpty.symm ▸ PremiseDAG.nil
  have active : PremiseDAG entries unique environment view.active [] := activeEmpty.symm ▸ PremiseDAG.nil
  have valid : RuleLemma unique environment view := ((rule fuel unique view).get checked).down
  exact Eq.mp (congrArg (ProofDAG entries unique environment reference) context)
    (ProofDAG.inference view declared active inference valid)

private def retainedPremise : ProofDAG graph.objects unique approval conditionalRef [hypothesisRef] :=
  @leafProof graph.objects approval conditionalRef checkedView unique certifyMethod 8 checkedConditionalMethod
    conditionalDeclared conditionalActive conditionalIsInference [hypothesisRef] conditionalContext

private theorem singletonCut (reference : TypedRef "assumption") : cutClosure [reference] [reference] reference = [reference] := by
  simp [cutClosure, canonicalRefs]

theorem circularContextRetained : cutClosure [hypothesisRef] [hypothesisRef] hypothesisRef = [hypothesisRef] :=
  singletonCut hypothesisRef

private def retainedCut : ProofDAG graph.objects unique approval circularRef [hypothesisRef] :=
  Eq.mp (congrArg (ProofDAG graph.objects unique approval circularRef) circularContextRetained)
    (ProofDAG.cut cutView hypothesisRef hypothesis checkedView checkedView rfl
      sourceConclusionExact replacementConclusionExact retainedPremise retainedPremise)

private def rootFromView {bytes limits selector inventory depth entries environment reference}
    (src : SelectedSource bytes limits selector inventory depth)
    (same : src.view.packet.objects = entries) (selected : reference.raw = selector.expected)
    (view : CertificateView entries environment reference) {unique : Graph.UniqueEntries entries}
    {assumptions validations references}
    (proof : ProofDAG entries unique environment reference assumptions)
    (validated : PremiseDAG entries unique environment references validations)
    (order : rootCertificateRefs src.view.order = references) :
    ScientificRoot bytes limits selector inventory depth environment := by
  subst entries
  let certificate : SelectedCertificateSyntax bytes limits selector inventory depth :=
    ⟨src, reference, selected, view.header, view.witness, view.witnessSource, view.witnessValid,
      view.rule, view.conclusion⟩
  exact ⟨certificate, assumptions, proof, validations, order.symm ▸ validated⟩

private theorem rootFromView_receipt {bytes limits selector inventory depth entries environment reference}
    (src : SelectedSource bytes limits selector inventory depth)
    (same : src.view.packet.objects = entries) (selected : reference.raw = selector.expected)
    (view : CertificateView entries environment reference) {unique : Graph.UniqueEntries entries}
    {assumptions validations references}
    (proof : ProofDAG entries unique environment reference assumptions)
    (validated : PremiseDAG entries unique environment references validations)
    (order : rootCertificateRefs src.view.order = references) :
    assumptionReceipt (rootFromView src same selected view proof validated order) = .object [
      ("assumptions", .array (assumptions.map fun ref => .string ref.raw.digest)),
      ("conclusion", .string view.header.payload.value.conclusion.raw.digest),
      ("root", Graph.refValue reference.raw)] := by
  subst entries
  rfl

private def dependencyProof := PremiseDAG.cons retainedPremise (PremiseDAG.cons retainedCut PremiseDAG.nil)

private def retainedRoot := rootFromView source (congrArg Graph.Packet.objects sourceGraphExact) rfl
  cutView retainedCut dependencyProof checkedDependencyOrder

-- CIRCULAR_RECEIPT

private def circularReceiptLimits : Limits := {bytes := 4096, depth := 16, nodes := 128}
private theorem circularReceiptParsed : parseBytes circularReceiptBytes circularReceiptLimits = .ok circularReceiptValue := rfl

private theorem circularReceiptExact : Canonical.normalizeFast circularReceiptValue = assumptionReceipt retainedRoot := by
  unfold retainedRoot
  rw [rootFromView_receipt]
  change Canonical.normalizeFast circularReceiptValue = Value.object [("assumptions", .array [.string hypothesisRef.raw.digest]),
    ("conclusion", .string cutHeader.payload.value.conclusion.raw.digest), ("root", Graph.refValue circularRef.raw)]
  rw [circularConclusionExact]
  rfl

/-- The exact public receipt, original selected source and its cut proof. -/
def checkedCircularReceipt : CheckedAssumptionReceipt originalBytes circularReceiptBytes packetLimits circularReceiptLimits
    circularSelector inventory 32 approval :=
  ⟨retainedRoot, circularReceiptValue, circularReceiptParsed, circularReceiptExact⟩

theorem checkedCircularSource :
    Graph.decodePacketBytes originalBytes packetLimits = .ok checkedCircularReceipt.root.selected.source.view.packet ∧
      checkedCircularReceipt.root.selected.reference.raw = circularSelector.expected ∧
      Grammar.ByteDocument circularReceiptBytes checkedCircularReceipt.value ∧
      Grammar.Admissible circularReceiptLimits circularReceiptBytes checkedCircularReceipt.value ∧
      Canonical.normalize checkedCircularReceipt.value = assumptionReceipt checkedCircularReceipt.root :=
  checkedCircularReceipt.original

/-- Graph confirmation and receipt reconstruction bind the same decoded
packet, with the public receipt retaining its exact selected root. -/
theorem confirmedReceiptSource {hash packet receipt limits receiptLimits selector inventory depth approval}
    (confirmed : Graph.ConfirmedRoot hash packet limits selector inventory depth)
    (checked : CheckedAssumptionReceipt packet receipt limits receiptLimits selector inventory depth approval) :
    Graph.ObjectsHashBound hash checked.root.selected.source.view.packet.objects ∧
      checked.root.selected.reference.raw = selector.expected ∧
      Canonical.normalize checked.value = assumptionReceipt checked.root := by
  have same := Except.ok.inj (confirmed.source.1.symm.trans checked.original.1)
  exact ⟨by simpa only [← same] using confirmed.objectHashes,
    checked.original.2.1, checked.original.2.2.2.2⟩

#print axioms circularContextRetained
#print axioms checkedCircularReceipt
#print axioms checkedCircularSource
#print axioms confirmedReceiptSource

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

-- GRAPH_CONFIRMATION

end GeoLean.AssumptionKernel
