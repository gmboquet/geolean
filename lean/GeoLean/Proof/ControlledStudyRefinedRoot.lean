import GeoLean.Proof.ControlledStudyCoupledRoot
import GeoLean.Proof.RefinedCoupledStudyCoverageCompletion

/-! The request-bound controlled study with a same-packet refinement of the
registered full-gain statistical branch. -/
namespace GeoLean.Proof.ControlledStudyRefinedRoot

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Wire.Graph GeoLean.Dynamics
open GeoLean.Proof.ControlledStudy (Branch Handoff Rules)
open GeoLean.Proof.ControlledStudyOriginals (Hasher Selection Originals BranchFiles Pinned BranchBound)
open GeoLean.Proof.ControlledStudyCoupledRoot (Inputs RequestProjection Requested RequestMatches InputsMatch bindRequest)
open GeoLean.Proof.CoupledStudyCoverage (Prepared FittedCoverageFor)
open GeoLean.Proof.RefinedCoupledStudyCoverage (Refinement Ready preflight replayReady reference)
open GeoLean.Dynamics.SharedAgeInverseInputs (Custody Witnesses)
open GeoLean.Dynamics.ForcedSharedAgeSupport.FittedReadouts (likelihoodPrior)
open GeoLean.RecordedRun.ConfirmationWords (Pins)
open GeoLean.Statistics.SharedHistoryCoverage
open GeoLean.Statistics.SharedStudyCoverage (Anchors)

variable {interpret : Value → Option RequestProjection} {hash : Hasher}
variable {selected : Selection} {originals : Originals} {limits : Limits}
variable {inventory : InventoryWitness} {handoffs : List Handoff}
variable {bits resultBits : ℕ} {pins : Custody} {witnesses : Witnesses}
variable {witness : Pins} {anchors : Anchors} {inputs : Inputs}
variable {forwardPins : E2EForwardPublication.Custody}
variable {study : Prepared limits bits resultBits pins inputs.inverse witnesses inputs.statistical.execution anchors}
variable {refinement : Refinement study} {forcing : RefinedCoupledStudyCoverage.Selection}

def procedureLaw (procedure : Value) : Option String := do
  let .object fields := procedure | none
  let .object law ← field? fields "law" | none
  let .string identity ← field? law "identity" | none
  return identity

structure Checked (interpret : Value → Option RequestProjection) (hash : Hasher)
    (selected : Selection) (originals : Originals) (inventory : InventoryWitness)
    (handoffs : List Handoff) (witness : Pins)
    (refinement : Refinement study) (forcing : RefinedCoupledStudyCoverage.Selection)
    (forwardPins : E2EForwardPublication.Custody) where
  root : Requested interpret hash selected originals limits inventory handoffs
    (hash inputs.statistical.execution) inputs
  ready : Ready refinement forcing inputs.statistical.procedure inputs.identification forwardPins inputs.forward
  law : procedureLaw ready.procedure = some root.request.scope.law
  science : RefinedCoupledStudyCoverage.Checked (statistical := inputs.statistical) ready witness
  coverage : root.request.minimumCoverage ≤ science.result.published.coverage

inductive Refusal where
  | root
  | preflight (reason : CoupledStudyCoverage.Refusal)
  | law
  | statistics (reason : StatisticsRefusal)
  | coverageMinimum

/-- Bind the request's protocol field to the original execution byte hash.
The scientific preflight checks the embedded protocol identity on that same
execution. The caller authenticates and selects the campaign before opening it. -/
def replay (interpret : Value → Option RequestProjection) (hash : Hasher)
    (selected : Selection) (originals : Originals) (inventory : InventoryWitness)
    (handoffs : List Handoff) (witness : Pins) (refinement : Refinement study)
    (forcing : RefinedCoupledStudyCoverage.Selection) (forwardPins : E2EForwardPublication.Custody) :
    Except Refusal (Checked interpret hash selected originals inventory handoffs witness refinement forcing forwardPins) := do
  let some root := bindRequest interpret hash selected originals limits inventory handoffs
    (hash inputs.statistical.execution) inputs | throw .root
  let ready ← (preflight refinement forcing inputs.statistical.procedure inputs.identification
    forwardPins inputs.forward).mapError .preflight
  let .isTrue law := inferInstanceAs (Decidable
    (procedureLaw ready.procedure = some root.request.scope.law)) | throw .law
  let science ← (replayReady (statistical := inputs.statistical) ready witness).mapError .statistics
  let .isTrue coverage := inferInstanceAs (Decidable
    (root.request.minimumCoverage ≤ science.result.published.coverage)) | throw .coverageMinimum
  return ⟨root, ready, law, science, coverage⟩

def ScientificConclusion
    (checked : Checked interpret hash selected originals inventory handoffs witness refinement forcing forwardPins)
    (retain : Words checked.science.result.fitted.design →
      Fin checked.science.result.fitted.design.params.count → Bool) : Prop :=
  let result := checked.science.result
  result.published = expectedStatistics result.fitted.design result.counts ∧
  (19/20 : ℚ) ≤ result.published.coverage ∧
  checked.root.request.minimumCoverage ≤ result.published.coverage ∧
  ∃ prior, let ctx := study.inverse.inputs.context
    likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧
    FittedCoverageFor (statistical := inputs.statistical) study result
      (reference refinement checked.ready.parent.model) prior retain

/-- Compose the eight checked branch meanings with the original refined
coverage result. The request's minimum is checked on that same result. -/
theorem Checked.certified
    (checked : Checked interpret hash selected originals inventory handoffs witness refinement forcing forwardPins)
    (meaning : Branch → BranchFiles → Handoff → Prop)
    (proofs : Rules fun branch => meaning branch (originals.branches branch) (checked.root.graph.study.handoffs branch))
    (retain : Words checked.science.result.fitted.design →
      Fin checked.science.result.fitted.design.params.count → Bool) :
    ControlledStudy.Bound selected.study checked.root.graph.study.view checked.root.graph.study.handoffs ∧
    ObjectsHashBound hash checked.root.graph.study.view.packet.objects ∧
    Pinned hash originals.graph selected.graph ∧
    Pinned hash originals.rootRequest selected.rootRequest ∧
    (∀ branch, BranchBound hash selected originals checked.root.graph.study branch) ∧
    decodeBytes interpret originals.rootRequest limits = some checked.root.request ∧
    RequestMatches checked.root.request selected checked.root.graph.study (hash inputs.statistical.execution) ∧
    InputsMatch hash checked.root.request inputs ∧
    procedureLaw checked.ready.procedure = some checked.root.request.scope.law ∧
    (∀ branch, meaning branch (originals.branches branch) (checked.root.graph.study.handoffs branch)) ∧
    ScientificConclusion checked retain := by
  obtain ⟨graphBound, graphPinned, requestPinned, branchesPinned, measured⟩ := checked.root.graph.source_meaning
  obtain ⟨report, minimum, fitted⟩ := checked.science.coverage retain
  exact ⟨graphBound, measured, graphPinned, requestPinned, branchesPinned, checked.root.originalRequest,
    checked.root.selection, checked.root.scientificInputs, checked.law, proofs.all, report, minimum, checked.coverage, fitted⟩

#print axioms Checked.certified

end GeoLean.Proof.ControlledStudyRefinedRoot
