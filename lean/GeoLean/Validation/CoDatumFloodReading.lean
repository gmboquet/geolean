import GeoLean.Validation.CoDatumFloodRelease

/-! Verify the independently released elevation original for one
reserved role. The reading may cover several original supports only when
they all occur in its authenticated declaration. -/
namespace GeoLean.Validation.CoDatumFloodObservation

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire
open SharedBiasOriginals (Document Decoded ref?)

structure Reading where
  scope : SurveyScope
  key : SourceIndex
  instrument : SourceIndex
  supports : List SourceIndex
  observedAt : ℕ
  elevation : Elevation

private def elevation? (value : Value) : Option Elevation := do
  let .object raw := value | none
  let .string kind ← Fields.field? raw "kind" | none
  match kind with
  | "bounded" => do
    let fields ← Fields.object? ["kind", "interval_m"] value
    let band ← Fields.field? fields "interval_m" >>= SharedBiasOriginals.band? 256
    guard (band.1 ≤ band.2)
    return .bounded band
  | "at-least" => do
    let fields ← Fields.object? ["kind", "endpoint_m"] value
    return .atLeast (← Fields.field? fields "endpoint_m" >>= number?)
  | "at-most" => do
    let fields ← Fields.object? ["kind", "endpoint_m"] value
    return .atMost (← Fields.field? fields "endpoint_m" >>= number?)
  | _ => none

def decodeReading (value : Value) : Option Reading := do
  let fields ← Fields.object? ["format", "scope", "key", "instrument", "supports", "observed_at", "elevation"] value
  Fields.literal? "geolean-codatum-flood-reading/1" (← Fields.field? fields "format")
  return ⟨← Fields.field? fields "scope" >>= scope?, ← ref? fields "key", ← ref? fields "instrument",
    ← Fields.field? fields "supports" >>= Fields.array? decodeSourceReference,
    ← Fields.field? fields "observed_at" >>= second?, ← Fields.field? fields "elevation" >>= elevation?⟩

structure ReadingContext where
  scope : SurveyScope
  key : SourceIndex
  instrument : SourceIndex
  support : SourceIndex
  runFinishedAt : ℕ
  surveyAcquiredAt : ℕ

structure VerifiedReading (selected : ReadingContext) (pin : SourceIndex) (raw : Document)
    (limits : Limits) where
  decoded : Decoded decodeReading raw limits
  exact_original : raw.Binds pin
  same_role : decoded.val.scope = selected.scope ∧ decoded.val.key = selected.key ∧
    decoded.val.instrument = selected.instrument ∧ selected.support ∈ decoded.val.supports
  chronology : selected.runFinishedAt < decoded.val.observedAt ∧ decoded.val.observedAt ≤ selected.surveyAcquiredAt

inductive Readout (selected : ReadingContext) (limits : Limits) :
    Option SourceIndex → Option Document → Type
  | missing : Readout selected limits none none
  | original {pin raw} (checked : VerifiedReading selected pin raw limits) : Readout selected limits (some pin) (some raw)

def Readout.value {selected limits pin raw} : Readout selected limits pin raw → Elevation
  | .missing => .missing
  | .original checked => checked.decoded.val.elevation

inductive ReadingFailure
  | unexpectedBody
  | releasedBodyAbsent
  | originalMismatch
  | readingRejected
  | roleMismatch
  | chronologyRejected
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : ReadingFailure) :
    Except ReadingFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkReading (selected : ReadingContext) (limits : Limits) (pin : Option SourceIndex) (raw : Option Document) :
    Except ReadingFailure (Readout selected limits pin raw) :=
  match pin, raw with
  | none, none => .ok .missing
  | none, some _ => .error .unexpectedBody
  | some _, none => .error .releasedBodyAbsent
  | some pin, some original => do
    let bound ← require (original.Binds pin) .originalMismatch
    let decoded ← (match exact : Fields.decodeBytes decodeReading original.contents limits with
      | none => .error .readingRejected
      | some reading => .ok ⟨reading, exact⟩ : Except ReadingFailure (Decoded decodeReading original limits))
    let role ← require (decoded.val.scope = selected.scope ∧ decoded.val.key = selected.key ∧
      decoded.val.instrument = selected.instrument ∧ selected.support ∈ decoded.val.supports) .roleMismatch
    let time ← require (selected.runFinishedAt < decoded.val.observedAt ∧
      decoded.val.observedAt ≤ selected.surveyAcquiredAt) .chronologyRejected
    return .original ⟨decoded, bound.down, role.down, time.down⟩

theorem VerifiedReading.bound_original_scope {selected pin raw limits}
    (checked : VerifiedReading selected pin raw limits) :
    raw.Binds pin ∧ checked.decoded.val.scope = selected.scope ∧ selected.support ∈ checked.decoded.val.supports :=
  ⟨checked.exact_original, checked.same_role.1, checked.same_role.2.2.2⟩

#print axioms VerifiedReading.bound_original_scope

end GeoLean.Validation.CoDatumFloodObservation
