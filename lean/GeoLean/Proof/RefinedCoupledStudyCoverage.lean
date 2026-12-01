import GeoLean.Proof.CoupledStudyCoverage

/-! Prospective coverage on the full registered coupled gain, with narrower
terminal rows derived from a proof about the same continuum FEM packet. -/
namespace GeoLean.Proof.RefinedCoupledStudyCoverage

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Dynamics GeoLean.Statistics
open GeoLean.Dynamics.E2ECoupledForwardTerminals (PublicationOriginals Published checkPublication)
open GeoLean.Dynamics.FEMForcingTransfer (QoI)
open GeoLean.Dynamics.SharedAgeInverseInputs (OriginalRequest Custody Witnesses)
open GeoLean.Dynamics.ForcedSharedAgeSupport.InversePublication (PosteriorProjection)
open GeoLean.Proof.CoupledStudyCoverage (Prepared Refusal)
open GeoLean.Statistics.SharedHistoryCoverage
open GeoLean.Statistics.SharedStudyCoverage

structure Selection where
  coupledPublication : String
  coupledReport : String
  femRefinement : String
  terminalRefinement : String
  samplingModel : String

private def member? (value : Value) (key : String) : Option Value := do
  let .object fields := value | none
  field? fields key

/-- These pins are independently measured by the caller. The typed FEM proof
below, rather than the receipt text, establishes admissibility of the interval. -/
def checkForcingSelection (selected : Selection) (sampler : Value) : Option Unit := do
  let forcing ← member? sampler "registered_reservoir_forcing"
  let pins ← object? ["coupled_publication_sha256", "coupled_report_sha256", "fem_refinement_sha256",
    "terminal_refinement_sha256"] (← member? forcing "refinement")
  literal? selected.coupledPublication (← field? pins "coupled_publication_sha256")
  literal? selected.coupledReport (← field? pins "coupled_report_sha256")
  literal? selected.femRefinement (← field? pins "fem_refinement_sha256")
  literal? selected.terminalRefinement (← field? pins "terminal_refinement_sha256")
  literal? selected.samplingModel (← member? forcing "sampling_model_sha256")

/-- Keep the frozen numerical, transport, and statistical parts of the
radius separate. Refining terminal rows cannot relax them. -/
def FrozenBounds (d : Design) : Prop :=
  d.params.count = 256 ∧ d.params.numericalError = 1/20000 ∧ d.transport = 1/20000 ∧
  d.params.samplingRadius = 999/10000 ∧ d.params.totalRadius = 1999/20000 ∧
  d.params.risk = 1/80 ∧ d.radius = 1/10

instance (d : Design) : Decidable (FrozenBounds d) := by
  unfold FrozenBounds
  infer_instance

def targetFormat := "scicert-e2e-refined-full-gain-target-projection/1"

abbrev Interval := ℚ × ℚ

private def interval? (value : Value) : Option Interval := do
  let fields ← object? ["lower", "upper"] value
  let lower ← field? fields "lower" >>= rational? 8192
  let upper ← field? fields "upper" >>= rational? 8192
  guard (lower ≤ upper)
  return (lower, upper)

private def firstWeight (names : String × String) (value : Value) : Option Interval := do
  let fields ← object? [names.1, names.2] value
  let first ← field? fields names.1 >>= interval?
  let second ← field? fields names.2 >>= interval?
  guard (0 ≤ first.1 ∧ first.2 ≤ 1 ∧ second = (1 - first.2, 1 - first.1))
  return first

private def terminalRows (names : List String) (value : Value) :
    Option (List (String × Interval × Interval)) := do
  let fields ← object? names value
  names.mapM fun name => do
    let row ← object? ["reservoir_slow", "reservoir_fast"] (← field? fields name)
    return (name, ← field? row "reservoir_slow" >>= interval?, ← field? row "reservoir_fast" >>= interval?)

private def checkExpectations (reference : E2EForwardPublication.Projection) (weight : Interval)
    (value : Value) : Option Unit := do
  let fields ← object? ["diffusion_qoi", "reservoir_slow", "reservoir_fast", "history_posterior_probability"] value
  let [(_, firstSlow, firstFast), (_, secondSlow, secondFast)] := reference.terminals | none
  let mean ← field? fields "diffusion_qoi" >>= interval?
  let slow ← field? fields "reservoir_slow" >>= interval?
  let fast ← field? fields "reservoir_fast" >>= interval?
  let fitted ← field? fields "history_posterior_probability" >>= interval?
  guard (mean = (reference.mean, reference.mean) ∧ fitted = weight ∧
    slow = FEMReservoirSampling.mixtureBand weight firstSlow secondSlow ∧
    fast = FEMReservoirSampling.mixtureBand weight firstFast secondFast)

private def checkCell (names : String × String) (reference : E2EForwardPublication.Projection)
    (index : Nat) (original clipped weight : Interval) (value : Value) : Option Unit := do
  let fields ← object? ["original_cell_index", "original_continuum_qoi_enclosure", "continuum_qoi_enclosure",
    "posterior_history_weights", "terminal_enclosures", "target_expectation_enclosures"] value
  let foundIndex ← field? fields "original_cell_index" >>= natural? 8
  let parent ← field? fields "original_continuum_qoi_enclosure" >>= interval?
  let bounds ← field? fields "continuum_qoi_enclosure" >>= interval?
  let fitted ← field? fields "posterior_history_weights" >>= firstWeight names
  let rows ← field? fields "terminal_enclosures" >>= terminalRows [names.1, names.2]
  guard (foundIndex = index ∧ parent = original ∧ bounds = clipped ∧ fitted = weight ∧ rows = reference.terminals)
  checkExpectations reference weight (← field? fields "target_expectation_enclosures")

/-- Intersect the existing closed cells in their original order. Their
original fitted weights are carried unchanged and the global terminal rows
apply on each intersection, including a shared endpoint. -/
def checkCells (names : String × String) (partition : List Interval)
    (reference : E2EForwardPublication.Projection) (fit originalProjection : Value) : Option Unit := do
  let parents ← member? fit "cells" >>= array? (fun row => do
    let bounds ← member? row "continuum_qoi_enclosure" >>= interval?
    return (bounds, ← member? row "history_probabilities"))
  guard (parents.map Prod.fst = partition)
  let cells ← array? some originalProjection
  let clipped := parents.zipIdx.filterMap fun ((bounds, weights), index) =>
    let overlap := (max bounds.1 reference.continuum.1, min bounds.2 reference.continuum.2)
    if overlap.1 ≤ overlap.2 then some (index, bounds, overlap, weights) else none
  guard (!clipped.isEmpty ∧ clipped.length = cells.length)
  for ((index, bounds, overlap, weights), row) in clipped.zip cells do
    checkCell names reference index bounds overlap (← firstWeight names weights) row

def checkTarget (anchors : Anchors) (fitted : FittedDesign) (parent : Interval) (partition : List Interval)
    (reference : E2EForwardPublication.Projection) (law identification : Value) : Option Unit := do
  let fields ← object? ["format", "posterior_sha256", "proposal_sha256", "continuum_fem_packet_sha256",
    "history_order", "original_continuum_qoi_enclosure", "refined_continuum_qoi_enclosure",
    "original_continuum_dyadic_depth", "cells", "target_expectation_enclosures",
    "posterior_to_proposal_transport_upper", "frozen_transport_limit", "status"]
    (← member? law "shared_age_target_projection")
  literal? targetFormat (← field? fields "format")
  literal? "WITHIN_FROZEN_TRANSPORT" (← field? fields "status")
  literal? anchors.posterior (← field? fields "posterior_sha256")
  literal? anchors.proposal (← field? fields "proposal_sha256")
  literal? anchors.packet (← field? fields "continuum_fem_packet_sha256")
  let .array [.string first, .string second] ← field? fields "history_order" | none
  let coarse ← field? fields "original_continuum_qoi_enclosure" >>= interval?
  let refined ← field? fields "refined_continuum_qoi_enclosure" >>= interval?
  let depth ← field? fields "original_continuum_dyadic_depth" >>= natural? 3
  let limit ← field? fields "frozen_transport_limit" >>= rational? 8192
  let measured ← field? fields "posterior_to_proposal_transport_upper" >>= rational? 8192
  let p := fitted.design.posterior
  let weight := fitted.design.gridProbability
  guard (first = fitted.first ∧ second = fitted.second ∧ coarse = parent ∧ refined = reference.continuum ∧
    parent.1 ≤ refined.1 ∧ refined.1 < refined.2 ∧ refined.2 ≤ parent.2 ∧ refined ≠ parent ∧
    1 ≤ depth ∧ depth = anchors.partitionDepth ∧ limit = fitted.design.transport ∧
    measured = max (weight - p.lower) (p.upper - weight) ∧ measured ≤ limit)
  checkExpectations reference (p.lower, p.upper) (← field? fields "target_expectation_enclosures")
  let fit ← member? identification "fitted_shared_age_posterior"
  checkCells (fitted.first, fitted.second) partition reference fit (← field? fields "cells")

def checkDesign (selected : Selection) (anchors : Anchors) (fitted : FittedDesign)
    (parent : Interval) (partition : List Interval) (reference : E2EForwardPublication.Projection) (posterior : PosteriorProjection)
    (procedure identification : Value) : Option Unit := do
  guard (Matches fitted reference posterior ∧ fitted.design.Valid ∧ FrozenBounds fitted.design)
  expectedFit anchors fitted posterior identification
  let (law, sampler) ← samplerSource anchors fitted procedure
  literal? "scicert-e2e-fitted-posterior-sampling-projection/1" (← member? sampler "format")
  guard (anchors.scale = 1)
  checkForcingSelection selected sampler
  expectedForcing { anchors with samplingModel := selected.samplingModel } reference sampler
    E2EForwardPublication.ForcingLaw.coupled.tag
  let p := fitted.design.posterior
  checkExpectations reference (p.lower, p.upper) (← member? sampler "target_expectation_enclosures")
  checkTarget anchors fitted parent partition reference law identification

theorem checkDesign_sound {selected anchors fitted parent partition reference posterior procedure identification}
    (accepted : checkDesign selected anchors fitted parent partition reference posterior procedure identification = some ()) :
    Matches fitted reference posterior ∧ fitted.design.Valid ∧ FrozenBounds fitted.design := by
  unfold checkDesign at accepted
  obtain ⟨_, checked, _⟩ := Option.bind_eq_some_iff.mp accepted
  simpa [guard] using checked

variable {limits : Limits} {bits resultBits : ℕ} {pins : Custody} {raw : OriginalRequest}
variable {witnesses : Witnesses} {execution : List UInt8} {anchors : Anchors}

/-- The original parent interval still supplies the stage admission and
inverse fit. The new interval is nested and proved for the identical packet. -/
structure Refinement (study : Prepared limits bits resultBits pins raw witnesses execution anchors) where
  lower : ℚ
  upper : ℚ
  nested : study.inverse.inputs.claim.lower ≤ lower ∧ lower < upper ∧ upper ≤ study.inverse.inputs.claim.upper
  narrower : (lower, upper) ≠ (study.inverse.inputs.claim.lower, study.inverse.inputs.claim.upper)
  samePacket : QoI study.inverse.inputs.context.packet lower upper

/-- Recompute the narrower terminal reference on the two selected models.
The full signed affine transfer and the original terminal horizon are reused. -/
def reference {study : Prepared limits bits resultBits pins raw witnesses execution anchors}
    (refined : Refinement study) (model : GeoLean.E2EDiffusionMean.Model) : E2EForwardPublication.Projection :=
  let p := study.forward.projection
  let reg := study.inverse.inputs.trajectory.registration
  let baseline := study.inverse.inputs.trajectory.input.history.model.nominalOffset reg.slowForcing
  let shift := FEMReservoirSampling.driveBounds { reg with offset := reg.offset - baseline } refined.lower refined.upper
  { E2ECoupledForwardTerminals.reference p model with
    continuum := (refined.lower, refined.upper)
    derivativeShift := (shift.lower, shift.upper)
    terminals := (p.refinedRows refined.lower refined.upper).map (fun (name, row) => (name, row.slow, row.fast)) }

structure Ready {study : Prepared limits bits resultBits pins raw witnesses execution anchors}
    (refined : Refinement study) (selected : Selection) (procedureBytes identificationBytes : List UInt8)
    (forwardPins : E2EForwardPublication.Custody) (forwardRaw : PublicationOriginals) where
  sameParent : forwardPins.packet = anchors.packet ∧ forwardPins.samplingModel = anchors.samplingModel
  parent : Published study.forward forwardPins forwardRaw
  source : CoupledForwardCoverage.RegisteredSource anchors study.forward.protocol pins.inverse.alignment
    pins.ageSources.forcing study.inverse.inputs.trajectory
  procedure : Value
  identification : Value
  procedureRead : decodeBytes some procedureBytes limits = some procedure
  identificationRead : decodeBytes some identificationBytes limits = some identification
  fitted : FittedDesign
  fittedRead : decodeFittedDesign procedure = some fitted
  partition : List Interval
  originalPartition : ForcedSharedAgeSupport.registeredDyadicCells study.forward.alignment
    study.inverse.inputs.claim.lower study.inverse.inputs.claim.upper = some partition
  design : checkDesign selected anchors fitted parent.projection.continuum partition (reference refined parent.model)
    study.inverse.result.projection.posterior procedure identification = some ()
  roster : List (List String)
  frozen : frozenConfirmationRoster fitted.design fitted.first fitted.second study.forward.protocol procedure = some roster

/-- Only the original forward, inverse, identification, and prospective
procedure enter. The parent report and its coarse FEM band are retained. -/
def preflight {study : Prepared limits bits resultBits pins raw witnesses execution anchors}
    (refined : Refinement study) (selected : Selection) (procedureBytes identificationBytes : List UInt8)
    (forwardPins : E2EForwardPublication.Custody) (forwardRaw : PublicationOriginals) :
    Except Refusal (Ready refined selected procedureBytes identificationBytes forwardPins forwardRaw) := do
  let .isTrue sameParent := inferInstanceAs (Decidable
    (forwardPins.packet = anchors.packet ∧ forwardPins.samplingModel = anchors.samplingModel)) |
    throw .forwardPublication
  let some parent := checkPublication study.forward forwardPins forwardRaw | throw .forwardPublication
  let .isTrue source := inferInstanceAs (Decidable (CoupledForwardCoverage.RegisteredSource anchors
    study.forward.protocol pins.inverse.alignment pins.ageSources.forcing study.inverse.inputs.trajectory)) |
    throw .selection
  let some ⟨procedure, hProcedure⟩ := (decodeBytes some procedureBytes limits).attach | throw .statisticalDesign
  let some ⟨identification, hIdentification⟩ := (decodeBytes some identificationBytes limits).attach | throw .statisticalDesign
  let some ⟨fitted, hFitted⟩ := (decodeFittedDesign procedure).attach | throw .statisticalDesign
  let some ⟨partition, originalPartition⟩ := (ForcedSharedAgeSupport.registeredDyadicCells study.forward.alignment
    study.inverse.inputs.claim.lower study.inverse.inputs.claim.upper).attach | throw .statisticalDesign
  let .isTrue design := inferInstanceAs (Decidable (checkDesign selected anchors fitted parent.projection.continuum
    partition (reference refined parent.model) study.inverse.result.projection.posterior procedure identification = some ())) |
    throw .statisticalDesign
  let some ⟨roster, frozen⟩ := (frozenConfirmationRoster fitted.design fitted.first fitted.second
    study.forward.protocol procedure).attach | throw .statisticalDesign
  return ⟨sameParent, parent, source, procedure, identification, hProcedure, hIdentification, fitted, hFitted,
    partition, originalPartition, design, roster, frozen⟩

theorem Ready.design_sound {study : Prepared limits bits resultBits pins raw witnesses execution anchors}
    {refined : Refinement study} {selected procedureBytes identificationBytes forwardPins forwardRaw}
    (ready : Ready refined selected procedureBytes identificationBytes forwardPins forwardRaw) :
    Matches ready.fitted (reference refined ready.parent.model) study.inverse.result.projection.posterior ∧
    ready.fitted.design.Valid ∧ FrozenBounds ready.fitted.design :=
  checkDesign_sound ready.design

#print axioms checkDesign_sound
#print axioms Ready.design_sound

end GeoLean.Proof.RefinedCoupledStudyCoverage
