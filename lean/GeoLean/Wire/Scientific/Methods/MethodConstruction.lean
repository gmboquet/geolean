import GeoLean.Wire.Scientific.Methods.EnclosureMeanRules
import GeoLean.Wire.Scientific.Methods.PhysicalDecisionRules
import GeoLean.Wire.Scientific.Methods.CanonicalCoverageEvent
import GeoLean.Wire.Scientific.Methods.EventImplicationRule
import GeoLean.Wire.Scientific.Methods.EventUnionRule

namespace GeoLean.Scientific.Methods
open GeoLean.Wire GeoLean.Scientific.Objects GeoLean.Scientific.Claims GeoLean.Scientific.Roots

/- An owned registry dispatcher. There is no producer-supplied function pointer,
   module name or plugin implementation in the certificate format. -/
def certifyMethod {entries approval reference} (fuel : Nat) (unique : Graph.UniqueEntries entries)
    (view : CertificateView entries approval reference) : Option (PLift (RuleLemma unique approval view)) :=
  match view.witness with
  | .residual candidate model residual rhs stability => certifyResidual fuel unique view model candidate rhs residual stability
  | .coordinate candidate coordinate error model source => certifyCoordinate fuel unique view model candidate coordinate error source
  | .enclosure candidate error model source => certifyEnclosure fuel unique view model candidate error source
  | .mean experiment enclosure procedure tail => certifyMean fuel unique view experiment procedure enclosure tail
  | .physical coverage discrepancy bound procedure => certifyPhysical fuel unique view procedure coverage discrepancy bound
  | .falseAcceptance coverage threshold => certifyDecision unique view coverage threshold
  | .coverageEvent coverage event => certifyCoverageEvent fuel unique view coverage event
  | .eventImplication destination implication source => certifyEventImplication fuel unique view destination implication source
  | .eventUnion atoms => certifyEventUnion fuel unique view atoms
  | _ => certifyPrimitive fuel unique view

def buildMethodInference {entries unique approval reference} (fuel : Nat)
    (build : (r : TypedRef "certificate") → Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval r assumptions))
    (view : CertificateView entries approval reference) :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) :=
  buildInferenceWith certifyMethod fuel build view

def buildMethodProof {entries} (unique : Graph.UniqueEntries entries) (approval : EnvironmentApproval)
    (fuel : Nat) (reference : TypedRef "certificate") :
    Option ((assumptions : List (TypedRef "assumption")) × ProofDAG entries unique approval reference assumptions) :=
  buildProofWith certifyMethod unique approval fuel reference

def certifyMethodRoot (bytes : List UInt8) (limits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth fuel : Nat) (approval : EnvironmentApproval) :
    Option (ScientificRoot bytes limits selector inventory depth approval) :=
  certifyRootWith certifyMethod bytes limits selector inventory depth fuel approval

theorem certifyMethodRoot_sound {bytes limits selector inventory depth fuel approval root}
    (_ : certifyMethodRoot bytes limits selector inventory depth fuel approval = some root) (world : World)
    (holds : AssumptionsHold root.selected.source.unique root.assumptions world) :
    statementMeaning root.selected.source.unique root.selected.conclusion world := scientificRoot_conclusion root world holds

#print axioms certifyMethod
#print axioms buildMethodInference
#print axioms buildMethodProof
#print axioms certifyMethodRoot_sound
end GeoLean.Scientific.Methods
