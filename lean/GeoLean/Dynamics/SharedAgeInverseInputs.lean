import GeoLean.Dynamics.SharedAgeInversePublication

/-! Reconstruct the inputs to the joint inverse replay from the caller's
submitted documents and numeric witnesses. Custody pins are measured by
the verifier on the submitted buffers before invoking this checker. -/
namespace GeoLean.Dynamics.SharedAgeInverseInputs

open GeoLean.Wire GeoLean.Statistics
open GeoLean.FEM
open ForcedSharedAgeSupport (OriginalIdentities registeredCandidateNames registeredDyadicCells)
open ForcedSharedAgeSupport.InversePublication (PosteriorCustody)
open SharedAgeFitPublication (Context HistoryInput CellInput HistoryDocuments OriginalDocuments SourceBinding
  readOriginalGroups)
open SharedAgePosteriorPublication (Histories InnerAges Counts)

structure OriginalRequest where
  inverse : OriginalDocuments
  observationContext : List UInt8
  fossils : List UInt8

structure Custody where
  inverse : PosteriorCustody
  ageSources : OriginalIdentities
  observations : E2EObservationReplay.SourcePins

structure CellWitness where
  outward : List (List ℕ)
  chosen : List (Option ℕ)

structure HistoryWitness where
  outward : List (List ℕ)
  cells : List CellWitness

structure Witnesses where
  bounds : MixedSquareReplay.RequestedBounds
  observationPublication : E2EObservationReplay.Publication
  first : HistoryWitness
  second : HistoryWitness
  ages : List InnerAges

private def readValue (limits : Limits) (raw : List UInt8) : Option Value :=
  (parseBytes raw limits).toOption

private theorem readValue_sound {limits : Limits} {raw : List UInt8} {value : Value}
    (checked : readValue limits raw = some value) : Grammar.ByteDocument raw value := by
  unfold readValue at checked
  cases parsed : parseBytes raw limits with
  | error _ => simp [parsed, Except.toOption] at checked
  | ok found =>
    have same : found = value := by simpa [parsed, Except.toOption] using checked
    subst found
    exact (Grammar.decoder_sound raw limits value parsed).1

/-- Cell intervals come from the registered partition in order. Each
cell takes exactly one original trajectory and one numeric witness. -/
def readCells (limits : Limits) : List (ℚ × ℚ) → List (List UInt8) → List CellWitness → Option (List CellInput)
  | [], [], [] => some []
  | interval :: rest, raw :: files, witness :: evidence => do
    let trajectory ← readValue limits raw
    let cells ← readCells limits rest files evidence
    return ⟨⟨interval, trajectory, witness.outward⟩, witness.chosen⟩ :: cells
  | _, _, _ => none

theorem readCells_sound {limits : Limits} {partition : List (ℚ × ℚ)} {raw : List (List UInt8)}
    {witnesses : List CellWitness} {cells : List CellInput}
    (accepted : readCells limits partition raw witnesses = some cells) :
    List.Forall₂ (fun (cell : CellInput) doc => Grammar.ByteDocument doc cell.trajectory) cells raw ∧
    cells.map (fun cell => cell.interval) = partition := by
  induction partition generalizing raw witnesses cells with
  | nil =>
    cases raw <;> cases witnesses <;> simp [readCells] at accepted
    subst cells
    exact ⟨.nil, rfl⟩
  | cons interval partition ih =>
    cases raw with
    | nil => simp [readCells] at accepted
    | cons trajectory raw =>
      cases witnesses with
      | nil => simp [readCells] at accepted
      | cons witness witnesses =>
        unfold readCells at accepted
        obtain ⟨document, parsed, remaining⟩ := Option.bind_eq_some_iff.mp accepted
        obtain ⟨later, replayed, returned⟩ := Option.bind_eq_some_iff.mp remaining
        obtain ⟨bound, intervals⟩ := ih replayed
        have same : CellInput.mk ⟨interval, document, witness.outward⟩ witness.chosen :: later = cells :=
          Option.some.inj returned
        subst cells
        exact ⟨.cons (readValue_sound parsed) bound, congrArg (interval :: ·) intervals⟩

private def readHistory (limits : Limits) (partition : List (ℚ × ℚ)) (name : String)
    (source : HistoryDocuments) (witness : HistoryWitness) : Option HistoryInput := do
  let candidate ← readValue limits source.candidate
  let cells ← readCells limits partition source.cells witness.cells
  return ⟨name, candidate, witness.outward, cells⟩

private def HistoryBinding (input : HistoryInput) (source : HistoryDocuments) : Prop :=
  Grammar.ByteDocument source.candidate input.trajectory ∧
    List.Forall₂ (fun (row : CellInput) doc => Grammar.ByteDocument doc row.trajectory) input.cells source.cells

private theorem readHistory_sound {limits : Limits} {partition : List (ℚ × ℚ)} {name : String}
    {source : HistoryDocuments} {witness : HistoryWitness} {input : HistoryInput}
    (accepted : readHistory limits partition name source witness = some input) :
    HistoryBinding input source ∧ input.cells.map (fun cell => cell.interval) = partition := by
  unfold readHistory at accepted
  obtain ⟨candidate, parsed, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨cells, bound, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : HistoryInput.mk name candidate witness.outward cells = input := Option.some.inj returned
  subst input
  obtain ⟨cellSources, intervals⟩ := readCells_sound bound
  exact ⟨⟨readValue_sound parsed, cellSources⟩, intervals⟩

private def readHistories (limits : Limits) (partition : List (ℚ × ℚ))
    (first second : HistoryWitness) : List String → List HistoryDocuments → Option Histories
  | [firstName, secondName], [firstSource, secondSource] => do
    let a ← readHistory limits partition firstName firstSource first
    let b ← readHistory limits partition secondName secondSource second
    return ⟨a, b⟩
  | _, _ => none

private theorem readHistories_sound {limits : Limits} {partition : List (ℚ × ℚ)}
    {first second : HistoryWitness} {names : List String} {raw : List HistoryDocuments} {histories : Histories}
    (accepted : readHistories limits partition first second names raw = some histories) :
    List.Forall₂ HistoryBinding [histories.first, histories.second] raw ∧
    histories.first.cells.map (fun cell => cell.interval) = partition ∧
    histories.second.cells.map (fun cell => cell.interval) = partition := by
  unfold readHistories at accepted
  split at accepted
  next =>
    obtain ⟨a, firstRead, remaining⟩ := Option.bind_eq_some_iff.mp accepted
    obtain ⟨b, secondRead, returned⟩ := Option.bind_eq_some_iff.mp remaining
    have same : Histories.mk a b = histories := Option.some.inj returned
    subst histories
    obtain ⟨firstSource, firstIntervals⟩ := readHistory_sound firstRead
    obtain ⟨secondSource, secondIntervals⟩ := readHistory_sound secondRead
    exact ⟨.cons firstSource (.cons secondSource .nil), firstIntervals, secondIntervals⟩
  next => contradiction

structure Resolved where
  context : Context
  numerical : Value
  request : Value
  registration : Value
  affine : Value
  basePublication : Value
  observationContext : Value
  claim : MixedSquareReplay.Claim
  trajectory : RegisteredFEMPublication.Replay
  observations : E2EObservationReplay.Replayed
  histories : Histories

def Resolved.counts (result : Resolved) (witnesses : Witnesses) : Counts :=
  ⟨witnesses.observationPublication, result.observations.terms⟩

/-- Recover the registered context from one set of original documents.
Check the FEM, base trajectory, chronological sources and count witnesses
before handing the resolved inputs to the inverse report checker. -/
def resolve (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) : Option Resolved := do
  guard (pins.ageSources.chronology = pins.observations.chronology)
  let numerical ← readValue limits raw.inverse.numerical
  let request ← readValue limits raw.inverse.request
  let fem ← MixedSquareReplay.replay bits numerical request witnesses.bounds
  let registration ← readValue limits raw.inverse.registration
  let affine ← readValue limits raw.inverse.affine
  let base ← readValue limits raw.inverse.baseTrajectory
  let publication ← readValue limits raw.inverse.basePublication
  let trajectory ← RegisteredFEMPublication.replay bits resultBits pins.ageSources.forcing pins.ageSources.affineSource
    numerical registration affine base publication fem.packet fem.claim
  let protocol ← readValue limits raw.inverse.protocol
  let alignment ← readValue limits raw.inverse.alignment
  let observationContext ← readValue limits raw.observationContext
  let groups ← readOriginalGroups bits protocol alignment pins.ageSources raw.inverse.affine
    raw.inverse.chronology raw.inverse.readouts
  let observed ← E2EObservationReplay.replay pins.observations protocol observationContext
    raw.inverse.chronology raw.fossils witnesses.observationPublication
  E2EFossilPosterior.checkFit witnesses.observationPublication observed.terms
  let partition ← registeredDyadicCells alignment fem.claim.lower fem.claim.upper
  let names ← registeredCandidateNames protocol
  let histories ← readHistories limits partition witnesses.first witnesses.second names raw.inverse.histories
  let context : Context :=
    ⟨bits, resultBits, protocol, alignment, base, trajectory.registration, fem.packet, fem.claim.lower, fem.claim.upper,
      groups⟩
  return ⟨context, numerical, request, registration, affine, publication, observationContext,
    fem.claim, trajectory, observed, histories⟩

structure Checks (pins : Custody) (raw : OriginalRequest) (witnesses : Witnesses) (result : Resolved) : Prop where
  sources : ∀ inverse, Grammar.ByteDocument raw.inverse.inverse inverse →
    SourceBinding result.context raw.inverse pins.ageSources [result.histories.first, result.histories.second]
      result.numerical result.request result.registration result.affine result.basePublication inverse result.claim
      result.trajectory
  contextSource : Grammar.ByteDocument raw.observationContext result.observationContext
  observed : E2EObservationReplay.Checks pins.observations result.context.protocol result.observationContext
    raw.inverse.chronology raw.fossils result.observations.roster result.observations.observations
    result.observations.terms witnesses.observationPublication
  fitted : E2EFossilPosterior.FitChecks witnesses.observationPublication result.observations.terms
  orderedCells : ∃ partition,
    registeredDyadicCells result.context.alignment result.claim.lower result.claim.upper = some partition ∧
    result.histories.first.cells.map (fun cell => cell.interval) = partition ∧
    result.histories.second.cells.map (fun cell => cell.interval) = partition

theorem resolve_sound {limits bits resultBits pins raw witnesses result}
    (accepted : resolve limits bits resultBits pins raw witnesses = some result) :
    Checks pins raw witnesses result := by
  unfold resolve at accepted
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨numerical, numericalRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨request, requestRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨fem, femRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨registration, registrationRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨affine, affineRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨base, baseRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨publication, publicationRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨trajectory, trajectoryRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨protocol, protocolRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨alignment, alignmentRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨observationContext, contextRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨groups, groupRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨observed, observedRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, fitRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨partition, partitionRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨histories, historiesRead, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same := Option.some.inj returned
  subst result
  obtain ⟨historySources, firstIntervals, secondIntervals⟩ := readHistories_sound historiesRead
  refine ⟨?_, readValue_sound contextRead, E2EObservationReplay.replay_sound observedRead,
    E2EFossilPosterior.checkFit_sound (by simpa using fitRead),
    ⟨partition, partitionRead, firstIntervals, secondIntervals⟩⟩
  intro inverse inverseSource
  exact ⟨readValue_sound protocolRead, readValue_sound alignmentRead, readValue_sound numericalRead,
    readValue_sound requestRead, readValue_sound registrationRead, readValue_sound affineRead,
    readValue_sound baseRead, readValue_sound publicationRead, inverseSource,
    historySources, groupRead, MixedSquareReplay.replay_sound femRead,
    RegisteredFEMPublication.replay_sound trajectoryRead, rfl, rfl, rfl⟩

structure Replayed where
  inputs : Resolved
  result : SharedAgeInversePublication.OriginalReplay

def replay (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : OriginalRequest)
    (witnesses : Witnesses) : Option Replayed := do
  let inputs ← resolve limits bits resultBits pins raw witnesses
  let result ← SharedAgeInversePublication.replayBytes inputs.context pins.inverse inputs.histories
    (inputs.counts witnesses) witnesses.ages raw.inverse.inverse limits
  return ⟨inputs, result⟩

theorem replay_sound {limits bits resultBits pins raw witnesses result}
    (accepted : replay limits bits resultBits pins raw witnesses = some result) :
    Grammar.ByteDocument raw.inverse.inverse result.result.document ∧
    Grammar.Admissible limits raw.inverse.inverse result.result.document ∧
    E2EObservationReplay.FromOriginal pins.observations raw.inverse.protocol raw.observationContext
      raw.inverse.chronology raw.fossils witnesses.observationPublication ∧
    SharedAgeInversePublication.Consequences result.inputs.context pins.inverse result.inputs.histories
      (result.inputs.counts witnesses) result.result.document result.result.projection := by
  unfold replay at accepted
  obtain ⟨inputs, resolved, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨projection, replayed, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : Replayed.mk inputs projection = result := Option.some.inj returned
  subst result
  have checked := resolve_sound resolved
  have inverseSource : Grammar.ByteDocument raw.inverse.inverse projection.document := by
    unfold SharedAgeInversePublication.replayBytes at replayed
    obtain ⟨doc, grammar, _, mapped⟩ := Fields.decodeBytes_sound replayed
    obtain ⟨_, _, same⟩ := Option.map_eq_some_iff.mp mapped
    rw [← same]
    exact grammar
  exact SharedAgeInversePublication.original_registered_inverse (checked.sources _ inverseSource)
    checked.contextSource checked.observed checked.fitted replayed

theorem replay_sources {limits bits resultBits pins raw witnesses result}
    (accepted : replay limits bits resultBits pins raw witnesses = some result) :
    let input := result.inputs
    SourceBinding input.context raw.inverse pins.ageSources [input.histories.first, input.histories.second]
      input.numerical input.request input.registration input.affine input.basePublication result.result.document
      input.claim input.trajectory := by
  have document := (replay_sound accepted).1
  unfold replay at accepted
  obtain ⟨inputs, resolved, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨projection, _, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : Replayed.mk inputs projection = result := Option.some.inj returned
  subst result
  exact (resolve_sound resolved).sources _ document

/-- Both histories in an accepted original report use the same registered
cell intervals in partition order. -/
theorem replay_ordered_cells {limits bits resultBits pins raw witnesses result}
    (accepted : replay limits bits resultBits pins raw witnesses = some result) :
    let input := result.inputs
    ∃ partition,
      registeredDyadicCells input.context.alignment input.claim.lower input.claim.upper = some partition ∧
      input.histories.first.cells.map (fun cell => cell.interval) = partition ∧
      input.histories.second.cells.map (fun cell => cell.interval) = partition := by
  unfold replay at accepted
  obtain ⟨inputs, resolved, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨projection, _, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : Replayed.mk inputs projection = result := Option.some.inj returned
  subst result
  exact (resolve_sound resolved).orderedCells

#print axioms resolve_sound
#print axioms replay_sound
#print axioms replay_sources
#print axioms replay_ordered_cells

end GeoLean.Dynamics.SharedAgeInverseInputs
