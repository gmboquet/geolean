import GeoLean.Dynamics.RegisteredFEMPublication
import GeoLean.Dynamics.ForcedSharedAgeSupport
import GeoLean.Dynamics.AffineTerminalEnclosure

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

#print axioms ProjectedHistory.encloses
#print axioms OriginalProjection.source_meaning

end GeoLean.Dynamics.E2ECoupledForwardTerminals
