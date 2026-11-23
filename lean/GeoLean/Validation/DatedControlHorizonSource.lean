import GeoLean.Validation.DatedControlMechanismSource

/-! Resolve the source location and registered contact on the exact
selected age-depth archive. Every gap uses its original common parameter. -/
namespace GeoLean.Validation.DatedControls

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.ChronologyOriginals (RegisteredSample sampleRegisteredArchive sampleOriginalArchive
  sampleRegisteredArchive_projects)
open SharedBiasOriginals (Document)
open SharedSystematicConsistency (realBand)

structure CheckedHorizon (scope : StudyScope) (location : SourceIndex) (archive original : Document) where
  projected : RegisteredSample
  exact_archive : archive.Binds scope.archive
  exact_location : original.Binds location
  exact_prediction :
    sampleRegisteredArchive archive.contents original.contents scope.history = some projected
  ordered_support : projected.parameterSupport.1 ≤ projected.parameterSupport.2

inductive HorizonFailure
  | originalMismatch
  | locationRejected
  | parameterSupportRejected
  | contactMismatch
  | gapMismatch
  deriving DecidableEq, Repr

private def require (condition : Prop) [Decidable condition] (failure : HorizonFailure) :
    Except HorizonFailure (PLift condition) :=
  if holds : condition then .ok ⟨holds⟩ else .error failure

def checkHorizon (scope : StudyScope) (location : SourceIndex) (archive original : Document) :
    Except HorizonFailure (CheckedHorizon scope location archive original) := do
  let source ← require (archive.Binds scope.archive ∧ original.Binds location) .originalMismatch
  match exact : sampleRegisteredArchive archive.contents original.contents scope.history with
  | none => .error .locationRejected
  | some projected =>
    let support ← require (projected.parameterSupport.1 ≤ projected.parameterSupport.2) .parameterSupportRejected
    return ⟨projected, source.down.1, source.down.2, exact, support.down⟩

theorem CheckedHorizon.coefficients_exact {scope location archive original}
    (checked : CheckedHorizon scope location archive original) :
    sampleOriginalArchive archive.contents original.contents scope.history = some checked.projected.coefficients :=
  sampleRegisteredArchive_projects checked.exact_prediction

def Contact.accepts (contact : Contact) : ContactKind → Prop
  | .continuous => contact.deeper.incomingContact = "continuous" ∧ contact.gap = (0, 0)
  | .hiatus => contact.deeper.incomingContact = "hiatus" ∧ 0 < contact.gap.1

instance (contact : Contact) (kind : ContactKind) : Decidable (contact.accepts kind) := by
  cases kind <;> unfold Contact.accepts <;> infer_instance

structure CheckedContact (scope : StudyScope) (selected : RegisteredContact) (archive shallower deeper : Document) where
  first : CheckedHorizon scope selected.shallower archive shallower
  second : CheckedHorizon scope selected.deeper archive deeper
  match_horizons : (Contact.mk first.projected second.projected).Matches
  gap : (Contact.mk first.projected second.projected).accepts selected.kind

def checkContact (scope : StudyScope) (registered : RegisteredContact) (archive shallower deeper : Document) :
    Except HorizonFailure (CheckedContact scope registered archive shallower deeper) := do
  let first ← checkHorizon scope registered.shallower archive shallower
  let second ← checkHorizon scope registered.deeper archive deeper
  let contact : Contact := ⟨first.projected, second.projected⟩
  let horizon ← require contact.Matches .contactMismatch
  let gap ← require (contact.accepts registered.kind) .gapMismatch
  return ⟨first, second, horizon.down, gap.down⟩

theorem CheckedContact.hiatus_order {scope selected archive shallower deeper}
    (checked : CheckedContact scope selected archive shallower deeper) {parameter : ℝ}
    (inside : parameter ∈ realBand checked.first.projected.parameterSupport) (kind : selected.kind = .hiatus) :
    atCalibrationReal checked.first.projected.coefficients parameter <
      atCalibrationReal checked.second.projected.coefficients parameter := by
  have accepted := checked.gap
  rw [kind] at accepted
  exact (Contact.mk checked.first.projected checked.second.projected).positive_hiatus inside accepted.2

#print axioms CheckedHorizon.coefficients_exact
#print axioms CheckedContact.hiatus_order

end GeoLean.Validation.DatedControls
