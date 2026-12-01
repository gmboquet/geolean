import GeoLean.Dynamics.RegisteredFEMPublication
import GeoLean.Dynamics.ForcedSharedAgeSupport
import GeoLean.Dynamics.AffineTerminalEnclosure
import GeoLean.Dynamics.E2EForwardPublication

/-! Project the registered affine alternatives from the checked base history
and FEM input. No fitted likelihoods or observed outcomes enter the projection. -/
namespace GeoLean.Dynamics.E2ECoupledForwardTerminals

open GeoLean.Wire GeoLean.Wire.Fields Set
open GeoLean.FEM.AnisotropicSource (Packet)
open GeoLean.FEM.MixedSquareReplay (Claim)
open ForcedMultirateHistory ForcedSharedAgeSupport
open FEMForcingTransfer (Registration TransferConditions)
open ForcedSharedAgeSupport.FittedReadouts (TrajectoryAt)

def registeredHorizon (bits : ℕ) (execution : Value) : Option (ℚ × ℚ) := do
  let .object root := execution | none
  let .object model ← field? root "model" | none
  let .object reservoirs ← field? model "reservoirs" | none
  let .array [start, finish] ← field? reservoirs "horizon" | none
  return (← rational? bits start, ← rational? bits finish)

def checkAlignmentBase (alignment : Value) (affinePin registrationPin : String) : Option Unit := do
  let .object fields := alignment | none
  let sources ← object? ["affine_source", "forcing_registration", "chronology", "affine_observations"]
    (← field? fields "sources")
  literal? affinePin (← field? sources "affine_source")
  literal? registrationPin (← field? sources "forcing_registration")

def duration (base : History) (time : ℚ) : ℚ := time - base.initial.time

def Tail (base : History) (model : Model) (time : ℚ) : Prop :=
  model.lipschitz * duration base time / ((base.degree : ℚ) + 2) < 1

instance (base : History) (model : Model) (time : ℚ) : Decidable (Tail base model time) := by
  unfold Tail
  infer_instance

def candidateDrive (base : History) (model : Model) (reg : Registration) : Registration :=
  candidateRegistration reg base { base with model := model }

def errorRadius (base : History) (model : Model) (reg : Registration) (lower upper time : ℚ) : ℚ :=
  let drive := candidateDrive base model reg
  AffineTerminalEnclosure.radius model base.initial.value base.degree base.degree (duration base time)
    base.initial.numerical (AffineTerminalEnclosure.forcingRadius drive model lower upper)

structure Box where
  slow : ℚ × ℚ
  fast : ℚ × ℚ
  deriving DecidableEq, Repr

def box (base : History) (model : Model) (reg : Registration) (lower upper time : ℚ) : Box :=
  let center := AffineTerminalEnclosure.center model base.initial.value base.degree (duration base time)
  let radius := errorRadius base model reg lower upper time
  ⟨(center.slow - radius, center.slow + radius), (center.fast - radius, center.fast + radius)⟩

structure ProjectedHistory (protocol : Value) (base : History) (reg : Registration)
    (lower upper time : ℚ) (name : String) where
  model : Model
  selected : registeredCandidateModel protocol name base = some model
  tail : Tail base model time
  ordered : 0 ≤ errorRadius base model reg lower upper time

def projectHistory (protocol : Value) (base : History) (reg : Registration) (lower upper time : ℚ)
    (name : String) : Option (ProjectedHistory protocol base reg lower upper time name) := do
  match selected : registeredCandidateModel protocol name base with
  | none => none
  | some model =>
    let .isTrue tail := inferInstanceAs (Decidable (Tail base model time)) | none
    if ordered : 0 ≤ errorRadius base model reg lower upper time then
      return ⟨model, selected, tail, ordered⟩
    else none

def ProjectedHistory.bounds {protocol base reg lower upper time name}
    (row : ProjectedHistory protocol base reg lower upper time name) : Box :=
  box base row.model reg lower upper time

/-- Upstream admits the original registered FEM publication. The forecast
uses only that base result and the selected protocol's pre-fit declarations. -/
structure Projection (bits : ℕ) (protocol alignment : Value) (alignmentPin registrationPin : String)
    (base : RegisteredFEMPublication.Replay) (claim : Claim) where
  alignmentSelected : checkAlignmentRoster alignmentPin protocol = some ()
  registrationSelected : FEMReservoirSampling.checkRegistrationRoster registrationPin protocol = some ()
  law : checkRegisteredCandidateLaw alignment = some ()
  sameBase : checkAlignmentBase alignment base.registration.affineSourceSha256 registrationPin = some ()
  time : registeredHorizon bits protocol = some (base.input.history.initial.time, base.result.final.time)
  primaryName : String
  primary : registeredPrimaryCandidate protocol base.input.history = some primaryName
  firstName : String
  secondName : String
  roster : registeredCandidateNames protocol = some [firstName, secondName]
  first : ProjectedHistory protocol base.input.history base.registration claim.lower claim.upper base.result.final.time firstName
  second : ProjectedHistory protocol base.input.history base.registration claim.lower claim.upper base.result.final.time secondName

def project (bits : ℕ) (protocol alignment : Value) (alignmentPin registrationPin : String)
    (base : RegisteredFEMPublication.Replay) (claim : Claim) :
    Option (Projection bits protocol alignment alignmentPin registrationPin base claim) := do
  let .isTrue a := inferInstanceAs (Decidable (checkAlignmentRoster alignmentPin protocol = some ())) | none
  let .isTrue r := inferInstanceAs (Decidable (FEMReservoirSampling.checkRegistrationRoster registrationPin protocol = some ())) | none
  let .isTrue law := inferInstanceAs (Decidable (checkRegisteredCandidateLaw alignment = some ())) | none
  let .isTrue linked := inferInstanceAs (Decidable (checkAlignmentBase alignment base.registration.affineSourceSha256 registrationPin = some ())) | none
  let h := base.input.history
  let time := base.result.final.time
  let .isTrue horizon := inferInstanceAs (Decidable (registeredHorizon bits protocol = some (h.initial.time, time))) | none
  match primary : registeredPrimaryCandidate protocol h with
  | none => none
  | some primaryName =>
    match roster : registeredCandidateNames protocol with
    | some [firstName, secondName] =>
      let first ← projectHistory protocol h base.registration claim.lower claim.upper time firstName
      let second ← projectHistory protocol h base.registration claim.lower claim.upper time secondName
      return ⟨a, r, law, linked, horizon, primaryName, primary, firstName, secondName, roster, first, second⟩
    | _ => none

def Projection.rows {bits protocol alignment alignmentPin registrationPin base claim}
    (projection : Projection bits protocol alignment alignmentPin registrationPin base claim) : List (String × Box) :=
  [(projection.firstName, projection.first.bounds), (projection.secondName, projection.second.bounds)]

def reference {bits protocol alignment alignmentPin registrationPin base claim}
    (projection : Projection bits protocol alignment alignmentPin registrationPin base claim)
    (model : GeoLean.E2EDiffusionMean.Model) : E2EForwardPublication.Projection :=
  let reg := base.registration
  let baseline := base.input.history.model.nominalOffset reg.slowForcing
  let shift := FEMReservoirSampling.driveBounds { reg with offset := reg.offset - baseline } claim.lower claim.upper
  ⟨(model.initialLeft + model.initialRight) / 2, base.result.final.time, (claim.lower, claim.upper),
    (shift.lower, shift.upper), projection.rows.map (fun (name, row) => (name, row.slow, row.fast))⟩

structure OriginalProjection (limits : Limits) (bits : ℕ) (protocolBytes alignmentBytes : List UInt8)
    (alignmentPin registrationPin : String) (base : RegisteredFEMPublication.Replay) (claim : Claim) where
  protocol : Value
  alignment : Value
  protocolDecoded : decodeBytes some protocolBytes limits = some protocol
  alignmentDecoded : decodeBytes some alignmentBytes limits = some alignment
  projection : Projection bits protocol alignment alignmentPin registrationPin base claim

/-- Read the selected protocol and alignment bytes. As in the other original
replays the verifier measures the digest pins and supplies the checked FEM and
base-history replay. -/
def projectOriginal (limits : Limits) (bits : ℕ) (protocolBytes alignmentBytes : List UInt8)
    (alignmentPin registrationPin : String) (base : RegisteredFEMPublication.Replay) (claim : Claim) :
    Option (OriginalProjection limits bits protocolBytes alignmentBytes alignmentPin registrationPin base claim) := do
  match protocolDecoded : decodeBytes some protocolBytes limits with
  | none => none
  | some protocol =>
    match alignmentDecoded : decodeBytes some alignmentBytes limits with
    | none => none
    | some alignment =>
      let projection ← project bits protocol alignment alignmentPin registrationPin base claim
      return ⟨protocol, alignment, protocolDecoded, alignmentDecoded, projection⟩

theorem OriginalProjection.source_meaning {limits bits protocolBytes alignmentBytes alignmentPin registrationPin base claim}
    (checked : OriginalProjection limits bits protocolBytes alignmentBytes alignmentPin registrationPin base claim) :
    Grammar.ByteDocument protocolBytes checked.protocol ∧ Grammar.ByteDocument alignmentBytes checked.alignment := by
  obtain ⟨_, protocol, _, sameProtocol⟩ := decodeBytes_sound checked.protocolDecoded
  obtain ⟨_, alignment, _, sameAlignment⟩ := decodeBytes_sound checked.alignmentDecoded
  exact ⟨Option.some.inj sameProtocol ▸ protocol, Option.some.inj sameAlignment ▸ alignment⟩

structure PublicationOriginals where
  source : List UInt8
  publication : List UInt8

structure Published {limits bits execution alignment alignmentPin registrationPin base claim}
    (original : OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim)
    (custody : E2EForwardPublication.Custody) (raw : PublicationOriginals) where
  pins : custody.registration = registrationPin ∧ custody.reservoirModel = base.registration.affineSourceSha256
  source : Value
  sourceDecoded : decodeBytes some raw.source limits = some source
  model : GeoLean.E2EDiffusionMean.Model
  sourceModel : GeoLean.E2EDiffusionMean.decodeProtocolModel source = some model
  executionModel : GeoLean.E2EDiffusionMean.decodeProtocolModel original.protocol = some model
  document : Value
  documentDecoded : decodeBytes some raw.publication limits = some document
  projection : E2EForwardPublication.Projection
  projected : E2EForwardPublication.readPublication .coupled bits custody source original.protocol base.registration
    [original.projection.firstName, original.projection.secondName] document = some projection
  sameProjection : projection = reference original.projection model

/-- The verifier independently measures the original report and custody
pins. Compare the decoded report to the prospective rows of the exact
registered execution and alignment. -/
def checkPublication {limits bits execution alignment alignmentPin registrationPin base claim}
    (original : OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim)
    (custody : E2EForwardPublication.Custody) (raw : PublicationOriginals) :
    Option (Published original custody raw) := do
  let .isTrue pins := inferInstanceAs (Decidable
    (custody.registration = registrationPin ∧ custody.reservoirModel = base.registration.affineSourceSha256)) | none
  let ⟨source, sourceDecoded⟩ ← (decodeBytes some raw.source limits).attach
  let ⟨model, sourceModel⟩ ← (GeoLean.E2EDiffusionMean.decodeProtocolModel source).attach
  let .isTrue executionModel := inferInstanceAs
    (Decidable (GeoLean.E2EDiffusionMean.decodeProtocolModel original.protocol = some model)) | none
  let ⟨document, documentDecoded⟩ ← (decodeBytes some raw.publication limits).attach
  let names := [original.projection.firstName, original.projection.secondName]
  let ⟨projection, projected⟩ ← (E2EForwardPublication.readPublication .coupled bits custody source original.protocol
    base.registration names document).attach
  let .isTrue sameProjection := inferInstanceAs (Decidable (projection = reference original.projection model)) | none
  return ⟨pins, source, sourceDecoded, model, sourceModel, executionModel, document, documentDecoded,
    projection, projected, sameProjection⟩

theorem Published.source_meaning {limits bits execution alignment alignmentPin registrationPin base claim}
    {original : OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim}
    {custody raw} (published : Published original custody raw) :
    Grammar.ByteDocument raw.source published.source ∧ Grammar.ByteDocument raw.publication published.document := by
  obtain ⟨_, source, _, sameSource⟩ := decodeBytes_sound published.sourceDecoded
  obtain ⟨_, report, _, sameReport⟩ := decodeBytes_sound published.documentDecoded
  exact ⟨Option.some.inj sameSource ▸ source, Option.some.inj sameReport ▸ report⟩

theorem Published.exact_mean {limits bits execution alignment alignmentPin registrationPin base claim}
    {original : OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim}
    {custody raw} (published : Published original custody raw) :
    GeoLean.E2EDiffusionMean.ExactMean published.model published.projection.mean := by
  rw [published.sameProjection]
  exact GeoLean.E2EDiffusionMean.exact_mean_sound rfl

private theorem scalar_mem {center radius : ℚ} {x : ℝ}
    (error : |(center : ℝ) - x| ≤ (radius : ℝ)) : x ∈ Icc ((center - radius : ℚ) : ℝ) ((center + radius : ℚ) : ℝ) := by
  obtain ⟨left, right⟩ := abs_le.mp error
  rw [Rat.cast_sub, Rat.cast_add]
  exact ⟨by linarith, by linarith⟩

/-- A later original replay can use the pre-fit row only after it matches
the registered candidate law and terminal time. -/
theorem ProjectedHistory.encloses {protocol base reg lower upper time name}
    (row : ProjectedHistory protocol base.history reg lower upper time name)
    {alignment : Value} {candidate : OriginalHistory} {result : Result} {packet : Packet} {solution : ℝ → RealPoint}
    (same : checkCandidateInput protocol alignment name base.history candidate.history = some ())
    (replayed : candidate.replayEnclosure = some result) (horizon : result.final.time = time)
    (registered : TransferConditions (candidateRegistration reg base.history candidate.history)
      packet candidate.history lower upper)
    (fem : FEMForcingTransfer.QoI packet lower upper)
    (trace : TrajectoryAt reg base candidate (FEMReservoirSampling.physicalOutput packet) solution) :
    (solution (time : ℝ)).1 ∈ Icc (row.bounds.slow.1 : ℝ) (row.bounds.slow.2 : ℝ) ∧
    (solution (time : ℝ)).2 ∈ Icc (row.bounds.fast.1 : ℝ) (row.bounds.fast.2 : ℝ) := by
  obtain ⟨chosen, initial, degree⟩ := checkCandidateInput_dynamics same
  have model : candidate.history.model = row.model := Option.some.inj (chosen.symm.trans row.selected)
  have tail : candidate.history.model.lipschitz * (result.final.time - candidate.history.initial.time) /
      ((candidate.history.degree : ℚ) + 2) < 1 := by
    rw [model, initial, degree, horizon]
    exact row.tail
  have error := AffineTerminalEnclosure.history_endpoint base.history.degree
    (OriginalHistory.replayEnclosure_checked replayed) tail (FEMReservoirSampling.physicalOutput_mem fem)
    registered trace.1 trace.2
  rw [model, initial, degree, horizon] at error
  have drive : candidateRegistration reg base.history candidate.history = candidateDrive base.history row.model reg := by
    simp only [candidateRegistration, candidateDrive, model]
  rw [drive] at error
  let center := AffineTerminalEnclosure.center row.model base.history.initial.value base.history.degree (duration base.history time)
  change dist center.real (solution (time : ℝ)) ≤ (errorRadius base.history row.model reg lower upper time : ℝ) at error
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at error
  exact ⟨scalar_mem error.1, scalar_mem error.2⟩

/-- Refine the terminal projection on a tighter certified interval for the
same continuum functional and the same candidate model. -/
def ProjectedHistory.refinedBounds {protocol base reg lower upper time name}
    (row : ProjectedHistory protocol base reg lower upper time name) (refinedLower refinedUpper : ℚ) : Box :=
  let drive := candidateDrive base row.model reg
  let duration := duration base time
  let r := AffineTerminalEnclosure.Parameter.commonRadius row.model drive base.initial.value
    base.degree base.degree duration base.initial.numerical refinedLower refinedUpper
  let centers := AffineTerminalEnclosure.Parameter.terminalCenters row.model drive base.initial.value
    base.degree duration refinedLower refinedUpper
  let refined := AffineTerminalEnclosure.Parameter.bounds centers r
  ⟨refined.1, refined.2⟩

def Projection.refinedRows {bits protocol alignment alignmentPin registrationPin base claim}
    (projection : Projection bits protocol alignment alignmentPin registrationPin base claim)
    (lower upper : ℚ) : List (String × Box) :=
  [(projection.firstName, projection.first.refinedBounds lower upper),
    (projection.secondName, projection.second.refinedBounds lower upper)]

/-- The original candidate's initial conditions, stage schedule and additive
transfer still supply its trajectory. Both continuum intervals are about the
same packet and its unique weak solution. -/
theorem ProjectedHistory.refinedEncloses {protocol base reg lower upper time name}
    (row : ProjectedHistory protocol base.history reg lower upper time name)
    {refinedLower refinedUpper : ℚ} {alignment : Value} {candidate : OriginalHistory}
    {result : Result} {packet : Packet} {solution : ℝ → RealPoint}
    (same : checkCandidateInput protocol alignment name base.history candidate.history = some ())
    (replayed : candidate.replayEnclosure = some result) (horizon : result.final.time = time)
    (registered : TransferConditions (candidateRegistration reg base.history candidate.history)
      packet candidate.history lower upper)
    (stageFEM : FEMForcingTransfer.QoI packet lower upper)
    (refinedFEM : FEMForcingTransfer.QoI packet refinedLower refinedUpper)
    (trace : TrajectoryAt reg base candidate (FEMReservoirSampling.physicalOutput packet) solution) :
    let box := row.refinedBounds refinedLower refinedUpper
    (solution (time : ℝ)).1 ∈ Icc (box.slow.1 : ℝ) (box.slow.2 : ℝ) ∧
    (solution (time : ℝ)).2 ∈ Icc (box.fast.1 : ℝ) (box.fast.2 : ℝ) := by
  obtain ⟨chosen, initial, degree⟩ := checkCandidateInput_dynamics same
  have model : candidate.history.model = row.model := Option.some.inj (chosen.symm.trans row.selected)
  have tail : candidate.history.model.lipschitz * (result.final.time - candidate.history.initial.time) /
      ((candidate.history.degree : ℚ) + 2) < 1 := by
    rw [model, initial, degree, horizon]
    exact row.tail
  have enclosure := AffineTerminalEnclosure.Parameter.history_endpoint base.history.degree
    (OriginalHistory.replayEnclosure_checked replayed) tail (FEMReservoirSampling.physicalOutput_mem refinedFEM)
    (FEMReservoirSampling.physicalOutput_mem stageFEM) registered trace.1 trace.2
  rw [model, initial, degree, horizon] at enclosure
  have drive : candidateRegistration reg base.history candidate.history = candidateDrive base.history row.model reg := by
    simp only [candidateRegistration, candidateDrive, model]
  rw [drive] at enclosure
  exact enclosure

#print axioms ProjectedHistory.encloses
#print axioms ProjectedHistory.refinedEncloses
#print axioms OriginalProjection.source_meaning
#print axioms Published.source_meaning
#print axioms Published.exact_mean

end GeoLean.Dynamics.E2ECoupledForwardTerminals
