import GeoLean.Dynamics.SharedAgeInverseInputs
import GeoLean.Dynamics.E2EForwardPublication

/-! Identification from one frozen forward and inverse study. A joint readout
mask is an outer support set. Point identification also needs a witnessed
trajectory and fit-only witnesses for both alternatives. -/
namespace GeoLean.Historical.SharedStudyIdentification

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Dynamics GeoLean.FEM Set
open ForcedSharedAgeSupport
open ForcedMultirateHistory (decodeOriginalHistory)
open ForcedSharedAgeSupport.FittedReadouts (CoherentAgeAssignment TrajectoryAt)
open SharedAgeFitPublication (Context HistoryInput CellInput VerifiedCells)
open SharedAgePosteriorPublication (Histories)
open FEMReservoirSampling (physicalOutput physicalOutput_mem)

def Compatible (ctx : Context) (input : HistoryInput) : Prop :=
  ∃ base candidate, decodeOriginalHistory ctx.bits ctx.resultBits ctx.base = some base ∧
    decodeOriginalHistory ctx.bits ctx.resultBits input.trajectory = some candidate ∧
    ∃ solution, TrajectoryAt ctx.registration base candidate (physicalOutput ctx.packet) solution ∧
      CoherentAgeAssignment ctx.groups candidate.history solution

def possible (input : HistoryInput) : Bool :=
  input.cells.any (fun cell => cell.outerAges.all (fun ages => !ages.isEmpty))

private theorem contains_actual_age {reg h q groups kept solution}
    (support : List.Forall₂ (AgeSupportAt reg h q) groups kept)
    (initial : dist h.initial.value.real (solution (h.initial.time : ℝ)) ≤ (h.initial.numerical : ℝ))
    (stages : ∀ entry ∈ h.stages,
      FEMForcingTransfer.FollowsConstant h.model reg.slowForcing entry.1 solution (reg.transferReal q))
    {ages : Group → ℕ}
    (coherent : ∀ group ∈ groups, ages group ∈ group.ages ∧
      ∀ reading ∈ group.readings, FitsReading group reading h solution (ages group)) :
    kept.all (fun row => !row.isEmpty) = true := by
  induction support with
  | nil => rfl
  | @cons group row groups kept bound _ ih =>
    have readout := coherent group (by simp)
    have member := bound solution initial stages (ages group) readout.1 readout.2
    have nonempty : (!row.isEmpty) = true := by
      cases row <;> simp_all
    exact Bool.and_eq_true_iff.mpr ⟨nonempty, ih (fun g member => coherent g (List.mem_cons_of_mem _ member))⟩

theorem possible_sound {ctx : Context} {input : HistoryInput} {partition : List (ℚ × ℚ)}
    (grid : registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition)
    (fem : FEMForcingTransfer.QoI ctx.packet ctx.lower ctx.upper)
    (cells : VerifiedCells ctx partition input) (compatible : Compatible ctx input) : possible input = true := by
  obtain ⟨band, listed, enclosed⟩ := (registeredDyadicCells_sound grid _).mpr (physicalOutput_mem fem)
  rw [← cells.1] at listed
  obtain ⟨cell, member, rfl⟩ := List.mem_map.mp listed
  obtain ⟨base, candidate, groups, baseRead, candidateRead, groupsRead, support⟩ :=
    replayCellAges_sound (cells.2 cell member)
  obtain ⟨actualBase, actualCandidate, actualBaseRead, actualCandidateRead, solution, trajectory, ages, coherent⟩ :=
    compatible
  have baseSame := Option.some.inj (baseRead.symm.trans actualBaseRead)
  have candidateSame := Option.some.inj (candidateRead.symm.trans actualCandidateRead)
  have rosterSame := Option.some.inj groupsRead
  subst actualBase
  subst actualCandidate
  subst groups
  exact List.any_eq_true.mpr ⟨cell, member,
    contains_actual_age (support _ enclosed) trajectory.1 trajectory.2 coherent⟩

private def completeCell (ctx : Context) (input : HistoryInput) (cell : CellInput) : Bool :=
  cell.chosenAges.all Option.isSome &&
    (replayCellWitness ctx.bits ctx.resultBits ctx.base input.trajectory cell.trajectory
      ctx.registration ctx.packet cell.interval.1 cell.interval.2 (some ctx.groups) cell.chosenAges).isSome

def witnessed (ctx : Context) (input : HistoryInput) : Bool :=
  input.cells.all (completeCell ctx input)

private theorem all_readout_choices {h solution groups choices}
    (checked : List.Forall₂ (GroupWitness h solution) groups choices)
    (complete : choices.all Option.isSome = true) :
    ∀ group ∈ groups, ∃ age ∈ group.ages, ∀ reading ∈ group.readings, FitsReading group reading h solution age := by
  induction checked with
  | nil => simp
  | @cons first choice groups choices readout _ ih =>
    obtain ⟨present, rest⟩ := Bool.and_eq_true_iff.mp complete
    intro group member
    rcases List.mem_cons.mp member with rfl | later
    · cases choice with
      | none => contradiction
      | some age => exact ⟨age, readout.1, readout.2⟩
    · exact ih rest group later

theorem witnessed_sound {ctx : Context} {input : HistoryInput} {partition : List (ℚ × ℚ)}
    (grid : registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition)
    (fem : FEMForcingTransfer.QoI ctx.packet ctx.lower ctx.upper)
    (cellIntervals : input.cells.map (fun cell => cell.interval) = partition)
    (checked : witnessed ctx input = true) : Compatible ctx input := by
  classical
  obtain ⟨band, listed, enclosed⟩ := (registeredDyadicCells_sound grid _).mpr (physicalOutput_mem fem)
  rw [← cellIntervals] at listed
  obtain ⟨cell, member, rfl⟩ := List.mem_map.mp listed
  have each := List.all_eq_true.mp checked cell member
  obtain ⟨complete, present⟩ := Bool.and_eq_true_iff.mp each
  obtain ⟨_, replayed⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨base, candidate, groups, baseRead, candidateRead, groupsRead, assignment⟩ :=
    replayCellWitness_sound replayed
  have rosterSame := Option.some.inj groupsRead
  subst groups
  obtain ⟨solution, initial, stages, choices⟩ := assignment _ enclosed
  have possible := all_readout_choices choices complete
  let ages := fun group => if member : group ∈ ctx.groups then Classical.choose (possible group member)
    else group.lowerAge
  refine ⟨base, candidate, baseRead, candidateRead, solution, ⟨initial, stages⟩, ages, ?_⟩
  intro group member
  simpa only [ages, dif_pos member] using Classical.choose_spec (possible group member)

structure Decision where
  retained : List String
  point : Option String
  deriving DecidableEq, Repr

def positiveFitted (posterior : InversePublication.PosteriorProjection) (name : String) : Bool :=
  match posterior.historyProbabilities.bind (fun histories => histories.lookup name) with
  | some (lower, _) => decide (0 < lower)
  | none => false

def decideSupport (ctx : Context) (histories : Histories) (fit : InversePublication.Projection)
    (posterior : InversePublication.PosteriorProjection) : Decision :=
  let registered := [histories.first, histories.second]
  let retained := registered.filter possible
  let point := match retained with
    | [only] => if fit.witnessed = histories.names ∧ posterior.status = "BOUNDED" ∧
        ctx.groups.any (fun group => group.partition == "confirmation") ∧
        witnessed ctx only = true ∧ positiveFitted posterior only.name = true
      then some only.name else none
    | _ => none
  ⟨retained.map HistoryInput.name, point⟩

theorem decision_retains {ctx : Context} {histories : Histories} {fit posterior}
    {partition : List (ℚ × ℚ)}
    (grid : registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition)
    (fem : FEMForcingTransfer.QoI ctx.packet ctx.lower ctx.upper)
    (cells : ∀ input ∈ [histories.first, histories.second], VerifiedCells ctx partition input)
    {input : HistoryInput} (registered : input ∈ [histories.first, histories.second])
    (compatible : Compatible ctx input) : input.name ∈ (decideSupport ctx histories fit posterior).retained :=
  List.mem_map.mpr ⟨input,
    List.mem_filter.mpr ⟨registered, possible_sound grid fem (cells input registered) compatible⟩, rfl⟩

theorem decision_point_sound {ctx : Context} {histories : Histories} {fit posterior}
    {partition : List (ℚ × ℚ)} {name : String}
    (grid : registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition)
    (fem : FEMForcingTransfer.QoI ctx.packet ctx.lower ctx.upper)
    (cells : ∀ input ∈ [histories.first, histories.second], VerifiedCells ctx partition input)
    (selected : (decideSupport ctx histories fit posterior).point = some name) :
    (∃ input ∈ [histories.first, histories.second], input.name = name ∧ Compatible ctx input) ∧
      (∀ input ∈ [histories.first, histories.second], Compatible ctx input → input.name = name) ∧
      fit.witnessed = histories.names ∧ posterior.status = "BOUNDED" ∧ positiveFitted posterior name = true := by
  have retain := @decision_retains ctx histories fit posterior partition grid fem cells
  unfold decideSupport at selected retain
  dsimp only at selected retain
  split at selected
  next only exactlyOne =>
    split at selected
    next registered =>
      have nameEq := Option.some.inj selected
      have member : only ∈ [histories.first, histories.second] := List.mem_of_mem_filter
        (by rw [exactlyOne]; simp)
      refine ⟨⟨only, member, nameEq, witnessed_sound grid fem (cells only member).1 registered.2.2.2.1⟩,
        ?_, registered.1, registered.2.1, nameEq ▸ registered.2.2.2.2⟩
      intro input registeredInput compatible
      have belongs := retain registeredInput compatible
      rw [exactlyOne] at belongs
      simpa [nameEq] using belongs
    next => contradiction
  next => contradiction

structure Originals where
  forward : E2EForwardPublication.OriginalDocuments
  inverse : SharedAgeInverseInputs.OriginalRequest
  identification : List UInt8

structure Custody where
  forward : E2EForwardPublication.Custody
  inverse : SharedAgeInverseInputs.Custody
  identificationCanonical : String

/-- The verifier measures the digest pins. Lean compares the actual shared
buffers as well as the corresponding registered role identities. -/
def SameOriginals (pins : Custody) (raw : Originals) : Prop :=
  raw.forward.execution = raw.inverse.inverse.protocol ∧
  raw.forward.numerical = raw.inverse.inverse.numerical ∧
  raw.forward.request = raw.inverse.inverse.request ∧
  raw.forward.registration = raw.inverse.inverse.registration ∧
  pins.forward.registration = pins.inverse.ageSources.forcing ∧
  pins.forward.packet = pins.inverse.inverse.femPacket ∧
  pins.identificationCanonical = pins.inverse.inverse.identification

instance (pins : Custody) (raw : Originals) : Decidable (SameOriginals pins raw) := by
  unfold SameOriginals
  infer_instance

def SameModel (forward : E2EForwardPublication.OriginalReplay) (inverse : SharedAgeInverseInputs.Resolved) : Prop :=
  forward.fem.packet = inverse.context.packet ∧
  forward.registration = inverse.context.registration ∧
  forward.fem.claim.lower = inverse.context.lower ∧ forward.fem.claim.upper = inverse.context.upper ∧
  forward.forward.reservoirs.histories.map GeoLean.E2EReservoirProjection.History.name = inverse.histories.names

instance (forward : E2EForwardPublication.OriginalReplay) (inverse : SharedAgeInverseInputs.Resolved) :
    Decidable (SameModel forward inverse) := by
  unfold SameModel
  infer_instance

def expectedFitted (inverse : SharedAgeInverseInputs.Replayed) : Option IdentificationPublication.Projection := do
  let ctx := inverse.inputs.context
  let histories := inverse.inputs.histories
  let fit := inverse.result.projection.fit
  let base ← decodeOriginalHistory ctx.bits ctx.resultBits ctx.base
  let assessed ← registeredPrimaryCandidate ctx.protocol base.history
  let partition ← registeredDyadicCells ctx.alignment ctx.lower ctx.upper
  let candidates : List IdentificationPublication.CandidateAges :=
    [histories.first, histories.second].map fun input =>
      ⟨input.name, input.coarseAges, input.cells.map (fun cell => cell.outerAges)⟩
  let expected := IdentificationPublication.fromOriginal assessed histories.names fit.witnessed ctx.groups
    partition candidates inverse.result.projection.posterior.status
  guard (expected.retained = fit.retained ∧ expected.masks = fit.masks)
  return expected

private def confirmFitted (inverse : SharedAgeInverseInputs.Replayed)
    (published : IdentificationPublication.Projection) : Option Unit := do
  let expected ← expectedFitted inverse
  guard (published = expected)

private theorem confirmFitted_sound {inverse published}
    (accepted : confirmFitted inverse published = some ()) : expectedFitted inverse = some published := by
  unfold confirmFitted at accepted
  obtain ⟨expected, derived, compared⟩ := Option.bind_eq_some_iff.mp accepted
  have same : published = expected := by simpa [guard] using compared
  simpa only [same] using derived

def checkFitted (pins : Custody) (inverse : SharedAgeInverseInputs.Replayed) (document : Value) :
    Option IdentificationPublication.Projection := do
  let published ← IdentificationPublication.decode document pins.inverse.inverse
  confirmFitted inverse published
  return published

theorem checkFitted_sound {pins inverse document result}
    (selected : checkFitted pins inverse document = some result) :
    IdentificationPublication.decode document pins.inverse.inverse = some result ∧
      expectedFitted inverse = some result := by
  unfold checkFitted at selected
  obtain ⟨published, decoded, remaining⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨_, checked, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : published = result := Option.some.inj returned
  subst result
  exact ⟨decoded, confirmFitted_sound (by simpa using checked)⟩

/-- Decode the exact original fitted publication before running the two upstream replays. -/
def readFittedOriginal (limits : Limits) (pins : Custody) (bytes : List UInt8) :
    Option (Value × IdentificationPublication.Projection) := do
  let document ← decodeBytes some bytes limits
  let fitted ← IdentificationPublication.decode document pins.inverse.inverse
  return (document, fitted)

private theorem readFittedOriginal_sound {limits pins bytes result}
    (read : readFittedOriginal limits pins bytes = some result) :
    Grammar.ByteDocument bytes result.1 ∧
      IdentificationPublication.decode result.1 pins.inverse.inverse = some result.2 := by
  unfold readFittedOriginal at read
  obtain ⟨document, decoded, remaining⟩ := Option.bind_eq_some_iff.mp read
  obtain ⟨fitted, admitted, returned⟩ := Option.bind_eq_some_iff.mp remaining
  cases Option.some.inj returned
  obtain ⟨parsed, original, _, same⟩ := Fields.decodeBytes_sound decoded
  cases Option.some.inj same
  exact ⟨original, admitted⟩

structure Replayed where
  forward : E2EForwardPublication.OriginalReplay
  inverse : SharedAgeInverseInputs.Replayed
  identification : Value
  fitted : IdentificationPublication.Projection
  decision : Decision

private def finishReplay (forward : E2EForwardPublication.OriginalReplay)
    (inverse : SharedAgeInverseInputs.Replayed) (document : Value)
    (fitted : IdentificationPublication.Projection) : Option Replayed := do
  guard (SameModel forward inverse.inputs)
  confirmFitted inverse fitted
  let decision := decideSupport inverse.inputs.context inverse.inputs.histories
    inverse.result.projection.fit inverse.result.projection.posterior
  return ⟨forward, inverse, document, fitted, decision⟩

/-- Check the new identification original, shared model and decision using
upstream values whose exact replay equations can be supplied separately. -/
def replayWithUpstreams (limits : Limits) (pins : Custody) (raw : Originals)
    (forward : E2EForwardPublication.OriginalReplay) (inverse : SharedAgeInverseInputs.Replayed) :
    Option Replayed := do
  guard (SameOriginals pins raw)
  let (document, fitted) ← readFittedOriginal limits pins raw.identification
  finishReplay forward inverse document fitted

def replay (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : Originals)
    (witnesses : SharedAgeInverseInputs.Witnesses) : Option Replayed := do
  guard (SameOriginals pins raw)
  let (document, fitted) ← readFittedOriginal limits pins raw.identification
  let forward ← E2EForwardPublication.replayBytes limits bits pins.forward raw.forward witnesses.bounds
  let inverse ← SharedAgeInverseInputs.replay limits bits resultBits pins.inverse raw.inverse witnesses
  finishReplay forward inverse document fitted

theorem replay_eq_withUpstreams {limits bits resultBits pins raw witnesses forward inverse}
    (forwardRead : E2EForwardPublication.replayBytes limits bits pins.forward raw.forward witnesses.bounds =
      some forward)
    (inverseRead : SharedAgeInverseInputs.replay limits bits resultBits pins.inverse raw.inverse witnesses =
      some inverse) :
    replay limits bits resultBits pins raw witnesses = replayWithUpstreams limits pins raw forward inverse := by
  by_cases same : SameOriginals pins raw <;>
    simp [replay, replayWithUpstreams, guard, same, forwardRead, inverseRead]

theorem mismatched_originals_refused {limits bits resultBits pins raw witnesses}
    (different : ¬ SameOriginals pins raw) : replay limits bits resultBits pins raw witnesses = none := by
  simp [replay, guard, different]

theorem invalid_identification_refused {limits bits resultBits pins raw witnesses}
    (invalid : readFittedOriginal limits pins raw.identification = none) :
    replay limits bits resultBits pins raw witnesses = none := by
  by_cases same : SameOriginals pins raw <;> simp [replay, guard, same, invalid]

structure Consequences (limits : Limits) (bits resultBits : ℕ) (pins : Custody) (raw : Originals)
    (witnesses : SharedAgeInverseInputs.Witnesses) (result : Replayed) : Prop where
  sameBytes : SameOriginals pins raw
  sameModel : SameModel result.forward result.inverse.inputs
  forward : E2EForwardPublication.FromOriginal limits bits pins.forward raw.forward result.forward
  inverse : SharedAgeInverseInputs.replay limits bits resultBits pins.inverse raw.inverse witnesses = some result.inverse
  identificationSource : Grammar.ByteDocument raw.identification result.identification
  fittedPublication : IdentificationPublication.decode result.identification pins.inverse.inverse = some result.fitted
  fittedMatches : expectedFitted result.inverse = some result.fitted
  retains : ∀ input ∈ [result.inverse.inputs.histories.first, result.inverse.inputs.histories.second],
    Compatible result.inverse.inputs.context input → input.name ∈ result.decision.retained
  point : ∀ name, result.decision.point = some name →
    (∃ input ∈ [result.inverse.inputs.histories.first, result.inverse.inputs.histories.second],
      input.name = name ∧ Compatible result.inverse.inputs.context input) ∧
    (∀ input ∈ [result.inverse.inputs.histories.first, result.inverse.inputs.histories.second],
      Compatible result.inverse.inputs.context input → input.name = name) ∧
    (∀ history ∈ result.inverse.inputs.histories.names,
      ∃ input ∈ [result.inverse.inputs.histories.first, result.inverse.inputs.histories.second],
        input.name = history ∧ SharedAgeFitPublication.Fit result.inverse.inputs.context input) ∧
    result.inverse.result.projection.posterior.status = "BOUNDED" ∧
      positiveFitted result.inverse.result.projection.posterior name = true

theorem replay_sound {limits bits resultBits pins raw witnesses result}
    (accepted : replay limits bits resultBits pins raw witnesses = some result) :
    Consequences limits bits resultBits pins raw witnesses result := by
  unfold replay at accepted
  obtain ⟨_, rawPins, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨⟨document, fitted⟩, identificationRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨forward, originalForward, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨inverse, originalInverse, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  unfold finishReplay at remaining
  obtain ⟨_, matched, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, compared, returned⟩ := Option.bind_eq_some_iff.mp remaining
  cases Option.some.inj returned
  have sameRaw : SameOriginals pins raw := by simpa [guard] using rawPins
  have same : SameModel forward inverse.inputs := by simpa [guard] using matched
  have forwardProof := E2EForwardPublication.replayBytes_sound originalForward
  obtain ⟨original, published⟩ := readFittedOriginal_sound identificationRead
  have agrees := confirmFitted_sound (by simpa using compared)
  have ⟨_, _, _, verifiedInverse⟩ := SharedAgeInverseInputs.replay_sound originalInverse
  have ⟨partition, grid, cells⟩ := verifiedInverse.fit.cellsChecked
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, fem, _, _, _⟩ := forwardProof
  have actualFEM := fem.enclosures.continuumOutput
  rw [same.1, same.2.2.1, same.2.2.2.1] at actualFEM
  exact ⟨sameRaw, same, E2EForwardPublication.replayBytes_sound originalForward, originalInverse,
    original, published, agrees, fun input member => decision_retains grid actualFEM cells member,
    fun name selected => by
      have warranted := decision_point_sound grid actualFEM cells selected
      refine ⟨warranted.1, warranted.2.1, ?_, warranted.2.2.2⟩
      intro history member
      exact verifiedInverse.fit.witnessed history (warranted.2.2.1.symm ▸ member)⟩

/-- Restore the original full soundness statement from two checked upstream
results and the new identification check. -/
theorem replayWithUpstreams_sound {limits bits resultBits pins raw witnesses forward inverse result}
    (forwardRead : E2EForwardPublication.replayBytes limits bits pins.forward raw.forward witnesses.bounds =
      some forward)
    (inverseRead : SharedAgeInverseInputs.replay limits bits resultBits pins.inverse raw.inverse witnesses =
      some inverse)
    (accepted : replayWithUpstreams limits pins raw forward inverse = some result) :
    Consequences limits bits resultBits pins raw witnesses result :=
  replay_sound ((replay_eq_withUpstreams forwardRead inverseRead).trans accepted)

#print axioms possible_sound
#print axioms witnessed_sound
#print axioms decision_retains
#print axioms decision_point_sound
#print axioms checkFitted_sound
#print axioms mismatched_originals_refused
#print axioms invalid_identification_refused
#print axioms replay_sound
#print axioms replayWithUpstreams_sound

end GeoLean.Historical.SharedStudyIdentification
