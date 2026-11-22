import GeoLean.Wire.Scientific.Roots.RootComposition
import GeoLean.Wire.Scientific.Roots.PrimitiveRules

namespace GeoLean.Scientific.Roots
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Claims

/- The callback is compiled verifier recursion, never producer code. -/
def buildPremises {entries unique approval}
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions)) :
    (refs : List (TypedRef "certificate")) →
    Option ((assumptions : List (TypedRef "assumption")) × PremiseDAG entries unique approval refs assumptions)
  | [] => some ⟨[],.nil⟩
  | reference::rest => do
    let first ← build reference
    let tail ← buildPremises build rest
    some ⟨_,.cons first.2 tail.2⟩

def buildCut {entries unique approval reference} (fuel : Nat)
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions))
    (view : CertificateView entries approval reference) (assumptionRef : TypedRef "assumption")
    (replacementRef sourceRef : TypedRef "certificate") (witness : view.witness = .cut assumptionRef replacementRef sourceRef) :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) := do
  let hypothesis ← readAssumption fuel entries assumptionRef
  if _authority : assumptionAdmissible hypothesis = true then
    let sourceView ← readCertificate fuel entries approval sourceRef
    let replacementView ← readCertificate fuel entries approval replacementRef
    if sourceOutput : view.header.payload.value.conclusion = sourceView.header.payload.value.conclusion then
      if replacementOutput : replacementView.header.payload.value.conclusion = hypothesis.object.payload.value.statement then
        let source ← build sourceRef
        let replacement ← build replacementRef
        some ⟨_,.cut view assumptionRef hypothesis sourceView replacementView witness sourceOutput replacementOutput source.2 replacement.2⟩
      else none
    else none
  else none

abbrev RuleBuilder :=
  {entries : List Graph.Entry} → {approval : EnvironmentApproval} → {reference : TypedRef "certificate"} →
  (fuel : Nat) → (unique : Graph.UniqueEntries entries) → (view : CertificateView entries approval reference) →
  Option (PLift (RuleLemma unique approval view))

def buildInferenceWith (rule : RuleBuilder) {entries unique approval reference} (fuel : Nat)
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions))
    (view : CertificateView entries approval reference) :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) := do
  if notCut : isCut view.witness = false then
    let proof ← rule fuel unique view
    let validated ← buildPremises build view.header.payload.value.premises
    let active ← buildPremises build view.active
    some ⟨_,.inference view validated.2 active.2 notCut proof.down⟩
  else none

def buildInference {entries unique approval reference} (fuel : Nat)
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions))
    (view : CertificateView entries approval reference) :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) :=
  buildInferenceWith certifyPrimitive fuel build view

abbrev BuiltProof {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (reference : TypedRef "certificate") :=
  (assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions

private def buildProofStep (rule : RuleBuilder) {entries} (unique : Graph.UniqueEntries entries)
    (approval : EnvironmentApproval) (fuel : Nat)
    (premise : (r : TypedRef "certificate") → Option (BuiltProof unique approval r))
    (reference : TypedRef "certificate") : Option (BuiltProof unique approval reference) := do
  let view ← readCertificate fuel entries approval reference
  match witness : view.witness with
  | .cut assumption replacement source => buildCut fuel premise view assumption replacement source witness
  | _ => buildInferenceWith rule fuel premise view

def buildProofWith (rule : RuleBuilder) {entries} (unique : Graph.UniqueEntries entries)
    (approval : EnvironmentApproval) : Nat → (r : TypedRef "certificate") → Option (BuiltProof unique approval r)
  | 0,_ => none
  | fuel+1,reference => buildProofStep rule unique approval (fuel+1) (buildProofWith rule unique approval fuel) reference

def buildProof {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (fuel : Nat) (reference : TypedRef "certificate") :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) :=
  buildProofWith certifyPrimitive unique approval fuel reference

def certifyRootWith (rule : RuleBuilder) (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth fuel : Nat) (approval : EnvironmentApproval) :
    Option (ScientificRoot bytes limits selector inventory depth approval) := do
  let selected ← readSelectedCertificate bytes limits selector inventory depth fuel
  let build := buildProofWith rule selected.source.unique approval fuel
  let proof ← build selected.reference
  let validated ← buildPremises build (rootCertificateRefs selected.source.view.order)
  some ⟨selected,proof.1,proof.2,validated.1,validated.2⟩

private def findBuiltProof {entries unique approval} (reference : TypedRef "certificate") :
    List ((r : TypedRef "certificate") × @BuiltProof entries unique approval r) →
    Option (BuiltProof unique approval reference)
  | [] => none
  | node :: tail =>
    if same : node.1 = reference then some (same ▸ node.2) else findBuiltProof reference tail

/-- Build each certificate once in the verified dependency order. Every
    premise comes from an earlier certificate and `fuel` bounds the reading
    and typing of each certificate's own statement and rule. -/
def certifySelectedRootInOrder (rule : RuleBuilder) {bytes limits selector inventory depth}
    (selected : SelectedCertificateSyntax bytes limits selector inventory depth)
    (fuel : Nat) (approval : EnvironmentApproval) :
    Option (ScientificRoot bytes limits selector inventory depth approval) := do
  let references := rootCertificateRefs selected.source.view.order
  let built ← references.foldlM (fun done reference => do
    let proof ← buildProofStep rule selected.source.unique approval fuel (fun r => findBuiltProof r done) reference
    some (⟨reference, proof⟩ :: done)) []
  let proof ← findBuiltProof selected.reference built
  let validated ← buildPremises (fun r => findBuiltProof r built) references
  some ⟨selected,proof.1,proof.2,validated.1,validated.2⟩

def certifyRoot (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth fuel : Nat) (approval : EnvironmentApproval) :
    Option (ScientificRoot bytes limits selector inventory depth approval) :=
  certifyRootWith certifyPrimitive bytes limits selector inventory depth fuel approval

theorem certifyRoot_sound {bytes limits selector inventory depth fuel approval root}
    (_ : certifyRoot bytes limits selector inventory depth fuel approval = some root) (world : World)
    (holds : AssumptionsHold root.selected.source.unique root.assumptions world) :
    statementMeaning root.selected.source.unique root.selected.conclusion world := scientificRoot_conclusion root world holds

#print axioms buildPremises
#print axioms buildCut
#print axioms buildInference
#print axioms buildProof
#print axioms certifyRoot_sound
end GeoLean.Scientific.Roots
