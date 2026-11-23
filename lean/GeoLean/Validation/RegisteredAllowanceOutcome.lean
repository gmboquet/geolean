import GeoLean.Validation.RegisteredAllowanceRevision
import GeoLean.Wire.GrammarCompleteness

/-! Original final comparison under the immutable selected criterion.
Authenticate prospective context and release metadata before admitting the
forecast and held-out bytes. A conditional bound retains its registered risk. -/
namespace GeoLean.Validation.RegisteredAllowanceOriginals

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open RegisteredAllowanceCriteria (Scope Observation Decision)
open SharedBiasOriginals (Document Decoded ref?)

structure TimedOriginal where
  original : SourceIndex
  time : ℕ

/-- Host-authenticated metadata, obtainable before the release body. -/
structure Selection where
  adoption : SourceIndex
  evaluation : SourceIndex
  forecast : TimedOriginal
  release : TimedOriginal

structure Permit (attempt : Prepared) (past : List Prepared) (selected : Selection) where
  lineage : Lineage attempt past
  same : selected.adoption = attempt.selected.original ∧ selected.evaluation = attempt.selected.header.evaluation
  after_opening : attempt.selected.header.opensAt ≤ selected.release.time
  prospective_forecast : selected.forecast.time < selected.release.time
  distinct : ([selected.adoption, selected.evaluation, attempt.adoption.decoded.val.basis,
    selected.forecast.original, selected.release.original].map SourceIndex.digest).Nodup

structure Forecast where
  scope : Scope
  evaluation : SourceIndex
  issuedAt : ℕ
  prediction : ℚ

structure Release where
  scope : Scope
  evaluation : SourceIndex
  forecast : SourceIndex
  groups : List SourceIndex
  availableAt : ℕ
  observation : Option Observation

def decodeForecast (value : Value) : Option Forecast := do
  let fields ← Fields.object? ["format", "scope", "evaluation", "issued_at", "prediction"] value
  Fields.literal? "geolean-registered-validation-forecast/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "evaluation",
    ← Fields.field? fields "issued_at" >>= tick?, ← Fields.field? fields "prediction" >>= number?⟩

private def observation? : Value → Option (Option Observation)
  | .null => some none
  | value => do
    let fields ← Fields.object? ["lower", "upper"] value
    let lower ← Fields.field? fields "lower" >>= number?
    let upper ← Fields.field? fields "upper" >>= number?
    if ordered : lower ≤ upper then some (some ⟨lower, upper, ordered⟩) else none

def decodeRelease (value : Value) : Option Release := do
  let fields ← Fields.object? ["format", "scope", "evaluation", "forecast", "groups", "available_at", "observation"] value
  Fields.literal? "geolean-registered-validation-observation/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "evaluation", ← ref? fields "forecast",
    ← Fields.field? fields "groups" >>= Fields.array? decodeSourceReference,
    ← Fields.field? fields "available_at" >>= tick?, ← Fields.field? fields "observation" >>= observation?⟩

inductive OutcomeFailure
  | selectionMismatch
  | releasedTooEarly
  | recordAlias
  | originalMismatch
  | forecastRejected
  | releaseRejected
  | forecastMismatch
  | releaseMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : OutcomeFailure) :
    Except OutcomeFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def admitOutcome {attempt past} (lineage : Lineage attempt past) (selected : Selection) :
    Except OutcomeFailure (Permit attempt past selected) := do
  let same ← require (selected.adoption = attempt.selected.original ∧
    selected.evaluation = attempt.selected.header.evaluation) .selectionMismatch
  let time ← require (attempt.selected.header.opensAt ≤ selected.release.time ∧
    selected.forecast.time < selected.release.time) .releasedTooEarly
  let distinct ← require (([selected.adoption, selected.evaluation, attempt.adoption.decoded.val.basis,
    selected.forecast.original, selected.release.original].map SourceIndex.digest).Nodup) .recordAlias
  return ⟨lineage, same.down, time.down.1, time.down.2, distinct.down⟩

structure Scored {attempt : Prepared} {past : List Prepared} {selected : Selection}
    (permit : Permit attempt past selected) (forecast release : Document) where
  prediction : Decoded decodeForecast forecast attempt.limits
  observation : Decoded decodeRelease release attempt.limits
  exact_originals : forecast.Binds selected.forecast.original ∧ release.Binds selected.release.original
  exact_forecast :
    prediction.val.scope = attempt.selected.scope ∧ prediction.val.evaluation = selected.evaluation ∧
      prediction.val.issuedAt = selected.forecast.time
  exact_release :
    observation.val.scope = attempt.selected.scope ∧ observation.val.evaluation = selected.evaluation ∧
      observation.val.forecast = selected.forecast.original ∧ observation.val.availableAt = selected.release.time ∧
        observation.val.groups = attempt.planned.decoded.val.heldOutGroups

def Scored.decision {attempt past selected} {permit : Permit attempt past selected} {forecast release}
    (checked : Scored permit forecast release) : Decision :=
  attempt.adoption.decoded.val.criteria.decide checked.prediction.val.prediction checked.observation.val.observation

def Scored.excess {attempt past selected} {permit : Permit attempt past selected} {forecast release}
    (checked : Scored permit forecast release) : Option AdoptedValidationSource.Band :=
  checked.observation.val.observation.map
    (attempt.adoption.decoded.val.criteria.band checked.prediction.val.prediction)

private def readOriginal {α : Type} (decode : Value → Option α) (original : Document) (limits : Limits)
    (failure : OutcomeFailure) : Except OutcomeFailure (Decoded decode original limits) :=
  match exact : Fields.decodeBytes decode original.contents limits with
  | none => .error failure
  | some result => .ok ⟨result, exact⟩

def score {attempt past selected} (permit : Permit attempt past selected) (forecast release : Document) :
    Except OutcomeFailure (Scored permit forecast release) := do
  let originals ← require (forecast.Binds selected.forecast.original ∧ release.Binds selected.release.original)
    .originalMismatch
  let prediction ← readOriginal decodeForecast forecast attempt.limits .forecastRejected
  let projected ← require (prediction.val.scope = attempt.selected.scope ∧
    prediction.val.evaluation = selected.evaluation ∧ prediction.val.issuedAt = selected.forecast.time) .forecastMismatch
  let observation ← readOriginal decodeRelease release attempt.limits .releaseRejected
  let comparison ← require (observation.val.scope = attempt.selected.scope ∧
    observation.val.evaluation = selected.evaluation ∧ observation.val.forecast = selected.forecast.original ∧
      observation.val.availableAt = selected.release.time ∧
      observation.val.groups = attempt.planned.decoded.val.heldOutGroups) .releaseMismatch
  return ⟨prediction, observation, originals.down, projected.down, comparison.down⟩

private theorem originalProjection {α : Type} {decode : Value → Option α} {left right : Document}
    {firstLimits secondLimits : Limits} (first : Decoded decode left firstLimits)
    (second : Decoded decode right secondLimits) (same : left.contents = right.contents) :
    first.val = second.val := by
  obtain ⟨leftValue, leftDocument, _, leftDecoded⟩ := Fields.decodeBytes_sound first.property
  obtain ⟨rightValue, rightDocument, _, rightDecoded⟩ := Fields.decodeBytes_sound second.property
  rw [same] at leftDocument
  rw [Grammar.byte_document_value_deterministic leftDocument rightDocument] at leftDecoded
  exact Option.some.inj (leftDecoded.symm.trans rightDecoded)

/-- Reopening the same release, prediction and original criterion fixes the
decision even if the verifier changes bounded parser fuel settings. -/
theorem Scored.decision_from_originals {first second : Prepared} {firstPast secondPast : List Prepared}
    {firstSelected secondSelected : Selection} {firstPermit : Permit first firstPast firstSelected}
    {secondPermit : Permit second secondPast secondSelected} {firstForecast secondForecast firstRelease secondRelease}
    (old : Scored firstPermit firstForecast firstRelease) (again : Scored secondPermit secondForecast secondRelease)
    (adoption : first.original.contents = second.original.contents)
    (prediction : firstForecast.contents = secondForecast.contents)
    (release : firstRelease.contents = secondRelease.contents) : old.decision = again.decision := by
  simp only [Scored.decision,
    originalProjection first.adoption.decoded second.adoption.decoded adoption,
    originalProjection old.prediction again.prediction prediction,
    originalProjection old.observation again.observation release]

theorem Scored.rejection_retained {first second : Prepared} {firstPast secondPast : List Prepared}
    {firstSelected secondSelected : Selection} {firstPermit : Permit first firstPast firstSelected}
    {secondPermit : Permit second secondPast secondSelected} {firstForecast secondForecast firstRelease secondRelease}
    (old : Scored firstPermit firstForecast firstRelease) (again : Scored secondPermit secondForecast secondRelease)
    (adoption : first.original.contents = second.original.contents)
    (prediction : firstForecast.contents = secondForecast.contents)
    (release : firstRelease.contents = secondRelease.contents)
    (rejected : old.decision = .rejected) : again.decision ≠ .within := by
  rw [← old.decision_from_originals again adoption prediction release, rejected]
  decide

#print axioms Scored.decision_from_originals
#print axioms Scored.rejection_retained

end GeoLean.Validation.RegisteredAllowanceOriginals
