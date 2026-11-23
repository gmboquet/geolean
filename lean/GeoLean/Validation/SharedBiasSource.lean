import GeoLean.Validation.SharedBiasWorldSource

/-! Original replay of a fixed required-world family. The published result
must retain every world's status, absent originals and decisive sources. -/
namespace GeoLean.Validation.SharedBiasSource

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedSystematicConsistency (Band)
open SharedBiasOriginals (ReadingPins Document Decoded OriginalDocument ref? band? scope?)
open SharedBiasWorld (Outcome)

structure WorldRegistration where
  selection : SharedBiasWorldSource.Selection
  bias : Band
  deriving DecidableEq

def WorldRegistration.registeredScope (item : WorldRegistration) : SharedBiasWorld.Registration :=
  item.selection.registration ⟨item.selection.calibration, item.bias⟩

def WorldRegistration.Valid (item : WorldRegistration) : Prop :=
  item.selection.readings ≠ [] ∧
    (item.selection.readings.map (SourceIndex.digest ∘ ReadingPins.observed)).Nodup ∧
    [item.selection.scope.world.digest, item.selection.scope.group.digest, item.selection.scope.unit.digest,
      item.selection.calibration.digest].Nodup ∧ item.bias.1 ≤ item.bias.2

instance (item : WorldRegistration) : Decidable item.Valid := by
  unfold WorldRegistration.Valid
  infer_instance

structure Request where
  worlds : List WorldRegistration
  deriving DecidableEq

structure Bounds where
  band : Band
  lowerSource : SourceIndex
  upperSource : SourceIndex
  deriving DecidableEq

structure Result where
  world : SourceIndex
  bounds : Option Bounds
  missing : List SourceIndex
  outcome : Outcome
  deriving DecidableEq

structure Report where
  request : SourceIndex
  worlds : List Result
  decision : Outcome

private def readingPins? (value : Value) : Option ReadingPins := do
  let fields ← Fields.object? ["prediction", "observation"] value
  return ⟨← ref? fields "prediction", ← ref? fields "observation"⟩

private def worldRegistration? (bits : ℕ) (value : Value) : Option WorldRegistration := do
  let fields ← Fields.object? ["scope", "calibration", "bias", "readings"] value
  let scope ← scope? (← Fields.field? fields "scope")
  let calibration ← ref? fields "calibration"
  let readings ← Fields.array? readingPins? (← Fields.field? fields "readings")
  return ⟨⟨scope, calibration, readings⟩, ← band? bits (← Fields.field? fields "bias")⟩

def decodeRequest (bits : ℕ) (value : Value) : Option Request := do
  let fields ← Fields.object? ["format", "worlds"] value
  Fields.literal? "geolean-shared-systematic-consistency/1" (← Fields.field? fields "format")
  return ⟨← Fields.array? (worldRegistration? bits) (← Fields.field? fields "worlds")⟩

private def outcome? : Value → Option Outcome
  | .string "contradictory" => some .contradictory
  | .string "open" => some .openOutcome
  | .string "conditional-compatible" => some .conditionalCompatible
  | _ => none

private def bounds? (bits : ℕ) : Value → Option (Option Bounds)
  | .null => some none
  | value => do
    let fields ← Fields.object? ["band", "lower_source", "upper_source"] value
    return some ⟨← band? bits (← Fields.field? fields "band"), ← ref? fields "lower_source", ← ref? fields "upper_source"⟩

private def worldResult? (bits : ℕ) (value : Value) : Option Result := do
  let fields ← Fields.object? ["world", "bounds", "missing", "outcome"] value
  return ⟨← ref? fields "world", ← bounds? bits (← Fields.field? fields "bounds"),
    ← Fields.array? decodeSourceReference (← Fields.field? fields "missing"), ← outcome? (← Fields.field? fields "outcome")⟩

def decodeReport (bits : ℕ) (value : Value) : Option Report := do
  let fields ← Fields.object? ["format", "request", "worlds", "decision"] value
  Fields.literal? "geolean-shared-systematic-consistency-result/1" (← Fields.field? fields "format")
  return ⟨← ref? fields "request", ← Fields.array? (worldResult? bits) (← Fields.field? fields "worlds"),
    ← outcome? (← Fields.field? fields "decision")⟩

def projectWorld (world : SharedBiasPortfolio.World) : Result :=
  match world.inspection with
  | none => ⟨world.registration.world, none, world.registration.required, .openOutcome⟩
  | some inspection =>
    let report := SharedBiasWorld.report world.registration inspection.slots
    ⟨world.registration.world,
      some ⟨report.bounds.band, report.bounds.lower.source, report.bounds.upper.source⟩,
      report.missing, report.outcome⟩

structure Pins where
  request : SourceIndex
  report : SourceIndex

structure Originals where
  request : Document
  report : Document
  worlds : List (Option SharedBiasWorldSource.Originals)

inductive Opened (limits : Limits) (bits : ℕ)
  | absent (selected : WorldRegistration)
  | present (selected : WorldRegistration) (originals : SharedBiasWorldSource.Originals)
      (checked : SharedBiasWorldSource.Certificate selected.selection originals limits bits)

def Opened.selected : Opened limits bits → WorldRegistration
  | .absent selected | .present selected _ _ => selected

def Opened.world : Opened limits bits → SharedBiasPortfolio.World
  | .absent selected => ⟨selected.registeredScope, none⟩
  | .present _ _ checked => checked.world

private abbrev OpenedWorlds (required : List WorldRegistration) (limits : Limits) (bits : ℕ) :=
  {worlds : List (Opened limits bits) // worlds.map Opened.selected = required}

structure Certificate (originals : Originals) (pins : Pins) (approved : Request) (limits : Limits) (bits : ℕ) where
  request : Decoded (decodeRequest bits) originals.request limits
  report : Decoded (decodeReport bits) originals.report limits
  exact_originals : originals.request.Binds pins.request ∧ originals.report.Binds pins.report
  exact_request : request.val = approved
  referenced_request : report.val.request = pins.request
  registered_valid : ∀ world ∈ approved.worlds, world.Valid
  opened : OpenedWorlds approved.worlds limits bits
  portfolio : SharedBiasPortfolio.Certificate (approved.worlds.map WorldRegistration.registeredScope)
    (opened.val.map Opened.world)
  projected : report.val.worlds = opened.val.map (projectWorld ∘ Opened.world)
  exact_decision : report.val.decision = SharedBiasPortfolio.decision (opened.val.map Opened.world)

inductive Failure
  | originalMismatch
  | requestRejected
  | reportRejected
  | selectionMismatch
  | requestReferenceMismatch
  | invalidWorldRegistration
  | worldCountMismatch
  | worldRejected (reason : SharedBiasWorldSource.Failure)
  | portfolioRejected (reason : SharedBiasPortfolio.Failure)
  | worldReportMismatch
  | decisionMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : Failure) :
    Except Failure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

private def openDocument {α : Type} (failure : Failure) (decode : Value → Option α)
    (original : Document) (limits : Limits) : Except Failure (Decoded decode original limits) :=
  match exact : Fields.decodeBytes decode original.contents limits with
  | none => .error failure
  | some doc => .ok ⟨doc, exact⟩

private def openOne (limits : Limits) (bits : ℕ) (selected : WorldRegistration)
    (original : Option SharedBiasWorldSource.Originals) :
    Except Failure {row : Opened limits bits // row.selected = selected} := do
  match original with
  | none => pure ⟨.absent selected, rfl⟩
  | some documents =>
    let checked ← (SharedBiasWorldSource.replay selected.selection documents limits bits).mapError .worldRejected
    pure ⟨.present selected documents checked, rfl⟩

private def openWorlds (limits : Limits) (bits : ℕ) :
    (required : List WorldRegistration) → List (Option SharedBiasWorldSource.Originals) →
      Except Failure (OpenedWorlds required limits bits)
  | [], [] => pure ⟨[], rfl⟩
  | selected :: rest, present :: other => do
    let head ← openOne limits bits selected present
    let tail ← openWorlds limits bits rest other
    pure ⟨head.val :: tail.val, by simp [head.property, tail.property]⟩
  | _, _ => throw .worldCountMismatch

def replay (originals : Originals) (pins : Pins) (approved : Request) (limits : Limits) (bits : ℕ) :
    Except Failure (Certificate originals pins approved limits bits) := do
  let identities ← require (originals.request.Binds pins.request ∧ originals.report.Binds pins.report) .originalMismatch
  let request ← openDocument .requestRejected (decodeRequest bits) originals.request limits
  let report ← openDocument .reportRejected (decodeReport bits) originals.report limits
  let selected ← require (request.val = approved) .selectionMismatch
  let reference ← require (report.val.request = pins.request) .requestReferenceMismatch
  let valid ← require (∀ world ∈ approved.worlds, world.Valid) .invalidWorldRegistration
  let opened ← openWorlds limits bits approved.worlds originals.worlds
  let portfolio ← (SharedBiasPortfolio.check (approved.worlds.map WorldRegistration.registeredScope)
    (opened.val.map Opened.world)).mapError .portfolioRejected
  let worlds ← require (report.val.worlds = opened.val.map (projectWorld ∘ Opened.world)) .worldReportMismatch
  let decision ← require (report.val.decision = SharedBiasPortfolio.decision (opened.val.map Opened.world)) .decisionMismatch
  return ⟨request, report, identities.down, selected.down, reference.down, valid.down, opened, portfolio, worlds.down,
    decision.down⟩

theorem Certificate.original_documents {originals pins approved limits bits}
    (checked : Certificate originals pins approved limits bits) :
    OriginalDocument (decodeRequest bits) originals.request limits approved ∧
      OriginalDocument (decodeReport bits) originals.report limits checked.report.val :=
  ⟨checked.exact_request ▸ Fields.decodeBytes_sound checked.request.property,
    Fields.decodeBytes_sound checked.report.property⟩

theorem Certificate.contradictory_original {originals pins approved limits bits}
    (checked : Certificate originals pins approved limits bits)
    (rejected : checked.report.val.decision = .contradictory) :
    ∃ result ∈ checked.report.val.worlds, result.outcome = .contradictory := by
  rw [checked.exact_decision] at rejected
  obtain ⟨world, retained, conflict⟩ := (SharedBiasPortfolio.decision_contradictory_iff _).mp rejected
  obtain ⟨item, opened, exact⟩ := List.mem_map.mp retained
  have selected : projectWorld world ∈ checked.report.val.worlds := by
    rw [checked.projected]
    exact List.mem_map.mpr ⟨item, opened, congrArg projectWorld exact⟩
  refine ⟨projectWorld world, selected, ?_⟩
  cases h : world.inspection with
  | none => simp [SharedBiasPortfolio.World.outcome, h] at conflict
  | some inspected => simpa [SharedBiasPortfolio.World.outcome, projectWorld, h] using conflict

#print axioms Certificate.original_documents
#print axioms Certificate.contradictory_original

end GeoLean.Validation.SharedBiasSource
