import GeoLean.Proof.ControlledStudyOriginals
import GeoLean.Proof.CoupledStudyCoverage

/-! Bind the requested coupled-coverage proposition to the selected graph and
the exact original inputs. The verifier supplies the candidate request
interpreter and the measured hash function, as well as the branch proofs. -/
namespace GeoLean.Proof.ControlledStudyCoupledRoot

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Wire.Graph
open GeoLean.Proof.ControlledStudy (Scope Branch Goal Handoff Replayed Rules)
open GeoLean.Proof.ControlledStudyOriginals (Hasher Pinned Selection Originals BranchFiles)
open GeoLean.Dynamics
open GeoLean.Statistics.SharedHistoryCoverage
open GeoLean.Dynamics.SharedAgeInverseInputs (OriginalRequest Custody Witnesses)
open GeoLean.Dynamics.E2ECoupledForwardTerminals (PublicationOriginals)
open GeoLean.Statistics.SharedStudyCoverage (Anchors)
open GeoLean.RecordedRun.ConfirmationWords (Pins)

/-- The four sets of original science bytes used by the coupled replay. -/
structure Inputs where
  forward : PublicationOriginals
  inverse : OriginalRequest
  statistical : StatisticalOriginals
  identification : List UInt8

def Inputs.files (inputs : Inputs) : List (String × List UInt8) :=
  let inverse := inputs.inverse.inverse
  let stats := inputs.statistical
  [("forward.source", inputs.forward.source), ("forward.publication", inputs.forward.publication),
    ("inverse.protocol", inverse.protocol), ("inverse.alignment", inverse.alignment),
    ("inverse.numerical", inverse.numerical), ("inverse.request", inverse.request),
    ("inverse.registration", inverse.registration), ("inverse.affine", inverse.affine),
    ("inverse.baseTrajectory", inverse.baseTrajectory), ("inverse.basePublication", inverse.basePublication),
    ("inverse.chronology", inverse.chronology), ("inverse.readouts", inverse.readouts),
    ("inverse.publication", inverse.inverse), ("inverse.observationContext", inputs.inverse.observationContext),
    ("inverse.fossils", inputs.inverse.fossils), ("identification", inputs.identification),
    ("statistics.execution", stats.execution), ("statistics.procedure", stats.procedure),
    ("statistics.publication", stats.publication), ("statistics.witnessedCampaign", stats.witness.witnessedCampaign),
    ("statistics.wordRequest", stats.witness.request), ("statistics.wordTranscript", stats.witness.transcript),
    ("statistics.outcomes", stats.witness.outcomes)] ++
  inverse.histories.zipIdx.flatMap (fun (history, index) =>
    (s!"inverse.history.{index}.trajectory", history.candidate) ::
      history.cells.zipIdx.map (fun (cell, part) => (s!"inverse.history.{index}.cell.{part}", cell)))

structure OriginalPin where
  role : String
  bytes : Nat
  sha256 : String
  deriving DecidableEq

def Inputs.measure (hash : Hasher) (inputs : Inputs) : List OriginalPin :=
  inputs.files.map fun (role, bytes) => ⟨role, bytes.length, hash bytes⟩

structure BranchSelection where
  branch : Branch
  goal : Goal
  source : String
  object : String
  receipt : String
  deriving DecidableEq

def selectedBranches (selected : Selection) (graph : Replayed) : List BranchSelection :=
  Branch.roster.map fun branch =>
    let selectedProof := selected.proofs branch
    let handoff := graph.handoffs branch
    ⟨branch, handoff.goal, selectedProof.source, selectedProof.object, handoff.receipt⟩

/-- The verifier's typed interpretation of the authorized original root
request. This is the checked data required of the interpreter. -/
structure RequestProjection where
  scope : Scope
  graph : String
  root : RootSelector
  branches : List BranchSelection
  inputs : List OriginalPin
  minimumCoverage : ℚ

def RequestMatches (request : RequestProjection) (selected : Selection) (graph : Replayed)
    (protocol : String) : Prop :=
  request.scope = selected.study.scope ∧ request.scope.protocol = protocol ∧
  request.graph = selected.graph ∧ request.root = selected.study.composedRoot ∧
  request.branches = selectedBranches selected graph ∧
  0 < request.minimumCoverage ∧ request.minimumCoverage ≤ 1

instance (request : RequestProjection) (selected : Selection) (graph : Replayed) (protocol : String) :
    Decidable (RequestMatches request selected graph protocol) := by
  unfold RequestMatches
  infer_instance

def InputsMatch (hash : Hasher) (request : RequestProjection) (inputs : Inputs) : Prop :=
  request.inputs = inputs.measure hash ∧
    request.inputs.all (fun pin => pin.bytes > 0 && digestSyntax pin.sha256) = true

instance (hash : Hasher) (request : RequestProjection) (inputs : Inputs) :
    Decidable (InputsMatch hash request inputs) := by
  unfold InputsMatch
  infer_instance

structure Requested (interpret : Value → Option RequestProjection) (hash : Hasher)
    (selected : Selection) (originals : Originals) (limits : Limits) (inventory : InventoryWitness)
    (handoffs : List Handoff) (protocol : String) (inputs : Inputs) where
  graph : ControlledStudyOriginals.Checked hash selected originals limits inventory handoffs
  request : RequestProjection
  originalRequest : decodeBytes interpret originals.rootRequest limits = some request
  selection : RequestMatches request selected graph.study protocol
  scientificInputs : InputsMatch hash request inputs

/-- Reconstruct the original graph and the interpreted, independently pinned
request before permitting a scientific replay. -/
def bindRequest (interpret : Value → Option RequestProjection) (hash : Hasher)
    (selected : Selection) (originals : Originals) (limits : Limits) (inventory : InventoryWitness)
    (handoffs : List Handoff) (protocol : String) (inputs : Inputs) :
    Option (Requested interpret hash selected originals limits inventory handoffs protocol inputs) := do
  let graph ← ControlledStudyOriginals.replay hash selected originals limits inventory handoffs
  let ⟨request, originalRequest⟩ ← (decodeBytes interpret originals.rootRequest limits).attach
  let .isTrue selection := inferInstanceAs (Decidable (RequestMatches request selected graph.study protocol)) | none
  let .isTrue scientificInputs := inferInstanceAs (Decidable (InputsMatch hash request inputs)) | none
  return ⟨graph, request, originalRequest, selection, scientificInputs⟩

theorem Requested.source_meaning {interpret hash selected originals limits inventory handoffs protocol inputs}
    (bound : Requested interpret hash selected originals limits inventory handoffs protocol inputs) :
    Pinned hash originals.rootRequest selected.rootRequest ∧
    (∃ document, Grammar.ByteDocument originals.rootRequest document ∧
      Grammar.Admissible limits originals.rootRequest document ∧ interpret document = some bound.request) ∧
    RequestMatches bound.request selected bound.graph.study protocol ∧
    InputsMatch hash bound.request inputs :=
  ⟨bound.graph.requestPinned, decodeBytes_sound bound.originalRequest, bound.selection, bound.scientificInputs⟩

theorem Requested.original_measurement {interpret hash selected originals limits inventory handoffs protocol inputs}
    (bound : Requested interpret hash selected originals limits inventory handoffs protocol inputs)
    {role bytes} (member : (role, bytes) ∈ inputs.files) :
    ⟨role, bytes.length, hash bytes⟩ ∈ bound.request.inputs ∧
      Pinned hash bytes (hash bytes) := by
  have pin : ⟨role, bytes.length, hash bytes⟩ ∈ bound.request.inputs := by
    rw [bound.scientificInputs.1]
    exact List.mem_map.mpr ⟨(role, bytes), member, rfl⟩
  have measured := List.all_eq_true.mp bound.scientificInputs.2 _ pin
  obtain ⟨size, digest⟩ := Bool.and_eq_true_iff.mp measured
  refine ⟨pin, ?_, digest, rfl⟩
  intro empty
  simp [empty] at size

variable {interpret : Value → Option RequestProjection} {hash : Hasher} {selected : Selection}
variable {originals : Originals} {limits : Limits} {inventory : InventoryWitness} {handoffs : List Handoff}
variable {bits resultBits : ℕ} {pins : Custody} {witnesses : Witnesses} {witness : Pins}
variable {anchors : Anchors} {forwardPins : E2EForwardPublication.Custody} {inputs : Inputs}

structure Checked (interpret : Value → Option RequestProjection) (hash : Hasher)
    (selected : Selection) (originals : Originals) (limits : Limits) (inventory : InventoryWitness)
    (handoffs : List Handoff) (bits resultBits : ℕ) (pins : Custody) (witnesses : Witnesses)
    (witness : Pins) (anchors : Anchors) (forwardPins : E2EForwardPublication.Custody) (inputs : Inputs) where
  root : Requested interpret hash selected originals limits inventory handoffs anchors.protocol inputs
  science : CoupledStudyCoverage.PublishedStudy limits bits resultBits pins inputs.inverse witnesses
    inputs.statistical witness anchors inputs.identification forwardPins inputs.forward
  coverage : root.request.minimumCoverage ≤ science.checked.statistics.result.published.coverage

inductive Refusal where
  | root
  | science (reason : CoupledStudyCoverage.Refusal)
  | coverageMinimum

def replay (interpret : Value → Option RequestProjection) (hash : Hasher)
    (selected : Selection) (originals : Originals) (limits : Limits) (inventory : InventoryWitness)
    (handoffs : List Handoff) (bits resultBits : ℕ) (pins : Custody) (witnesses : Witnesses)
    (witness : Pins) (anchors : Anchors) (forwardPins : E2EForwardPublication.Custody) (inputs : Inputs) :
    Except Refusal (Checked interpret hash selected originals limits inventory handoffs bits resultBits
      pins witnesses witness anchors forwardPins inputs) := do
  let some root := bindRequest interpret hash selected originals limits inventory handoffs anchors.protocol inputs |
    throw .root
  let science ← (CoupledStudyCoverage.replayPublished limits bits resultBits pins inputs.inverse witnesses
    inputs.statistical witness anchors inputs.identification forwardPins inputs.forward).mapError .science
  let .isTrue coverage := inferInstanceAs (Decidable
    (root.request.minimumCoverage ≤ science.checked.statistics.result.published.coverage)) | throw .coverageMinimum
  return ⟨root, science, coverage⟩

/-- The conclusion uses the minimum in the interpreted request and the
terminal values in the checked original publication. -/
def ScientificConclusion
    (checked : Checked interpret hash selected originals limits inventory handoffs bits resultBits
      pins witnesses witness anchors forwardPins inputs)
    (retain : Words checked.science.checked.statistics.result.fitted.design →
      Fin checked.science.checked.statistics.result.fitted.design.params.count → Bool) : Prop :=
  let result := checked.science.checked.statistics.result
  result.published = expectedStatistics result.fitted.design result.counts ∧
  (19/20 : ℚ) ≤ result.published.coverage ∧
  checked.root.request.minimumCoverage ≤ result.published.coverage ∧
  ∃ prior, let ctx := checked.science.checked.study.inverse.inputs.context
    ForcedSharedAgeSupport.FittedReadouts.likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧
    CoupledStudyCoverage.FittedCoverageAt checked.science.checked checked.science.publication.projection prior retain

/-- Compose the actual eight branch propositions with the coupled scientific
theorem on the original, request-selected data. -/
theorem Checked.certified
    (checked : Checked interpret hash selected originals limits inventory handoffs bits resultBits
      pins witnesses witness anchors forwardPins inputs)
    (meaning : Branch → BranchFiles → Handoff → Prop)
    (proofs : Rules fun branch => meaning branch (originals.branches branch) (checked.root.graph.study.handoffs branch))
    (retain : Words checked.science.checked.statistics.result.fitted.design →
      Fin checked.science.checked.statistics.result.fitted.design.params.count → Bool) :
    ControlledStudy.Bound selected.study checked.root.graph.study.view checked.root.graph.study.handoffs ∧
    ObjectsHashBound hash checked.root.graph.study.view.packet.objects ∧
    Pinned hash originals.graph selected.graph ∧
    Pinned hash originals.rootRequest selected.rootRequest ∧
    (∀ branch, ControlledStudyOriginals.BranchBound hash selected originals checked.root.graph.study branch) ∧
    decodeBytes interpret originals.rootRequest limits = some checked.root.request ∧
    RequestMatches checked.root.request selected checked.root.graph.study anchors.protocol ∧
    InputsMatch hash checked.root.request inputs ∧
    (∀ branch, meaning branch (originals.branches branch) (checked.root.graph.study.handoffs branch)) ∧
    ScientificConclusion checked retain := by
  obtain ⟨graphBound, graphPinned, requestPinned, branchesPinned, measured⟩ := checked.root.graph.source_meaning
  obtain ⟨⟨report, minimum⟩, fitted⟩ := checked.science.coverage retain
  exact ⟨graphBound, measured, graphPinned, requestPinned, branchesPinned, checked.root.originalRequest, checked.root.selection,
    checked.root.scientificInputs, proofs.all, report, minimum, checked.coverage, fitted⟩

#print axioms Requested.source_meaning
#print axioms Requested.original_measurement
#print axioms Checked.certified

end GeoLean.Proof.ControlledStudyCoupledRoot
