import GeoLean.Validation.AssemblageOriginalStudySelection

/-! Admit the selected original role manifest before replaying the
calibrated study. The result carries both exact selections and the
original observation determination. -/
namespace GeoLean.Validation.AssemblageObservation

open GeoLean.General (SourceIndex)
open GeoLean.Wire
open SharedBiasOriginals (Document)

inductive SelectedOriginalStudyFailure
  | selection (reason : OriginalStudySelectionFailure)
  | study (reason : OriginalStudyFailure)
  deriving DecidableEq

structure CheckedSelectedOriginalStudy (inputs : OriginalStudyInputs) (pin : SourceIndex)
    (manifest : Document) (limits : Limits) where
  selection : CheckedOriginalStudySelection inputs pin manifest limits
  study : CheckedOriginalStudy inputs limits

def checkSelectedOriginalStudy (inputs : OriginalStudyInputs) (pin : SourceIndex)
    (manifest : Document) (limits : Limits) :
    Except SelectedOriginalStudyFailure (CheckedSelectedOriginalStudy inputs pin manifest limits) := do
  let selection ← (checkOriginalStudySelection inputs pin manifest limits).mapError .selection
  let study ← (checkOriginalStudy inputs limits).mapError .study
  return ⟨selection, study⟩

structure SelectedOriginalStudyResult where
  manifest : SourceIndex
  sources : OriginalStudySelection
  study : OriginalStudyResult
  deriving DecidableEq

def CheckedSelectedOriginalStudy.result {inputs pin manifest limits}
    (checked : CheckedSelectedOriginalStudy inputs pin manifest limits) : SelectedOriginalStudyResult :=
  ⟨pin, checked.selection.decoded.val, checked.study.result⟩

def replaySelectedOriginalStudy (inputs : OriginalStudyInputs) (pin : SourceIndex)
    (manifest : Document) (limits : Limits) : Except SelectedOriginalStudyFailure SelectedOriginalStudyResult :=
  (checkSelectedOriginalStudy inputs pin manifest limits).map CheckedSelectedOriginalStudy.result

theorem CheckedSelectedOriginalStudy.result_sources {inputs pin manifest limits}
    (checked : CheckedSelectedOriginalStudy inputs pin manifest limits) :
    manifest.Binds checked.result.manifest ∧
      Fields.decodeBytes decodeOriginalStudySelection manifest.contents limits = some checked.result.sources ∧
        checked.result.sources = inputs.sourceSelection :=
  ⟨checked.selection.exact_original, checked.selection.decoded.property, checked.selection.exact_selection⟩

theorem CheckedSelectedOriginalStudy.result_sound {inputs pin manifest limits}
    (checked : CheckedSelectedOriginalStudy inputs pin manifest limits) :
    NormalizedReplay checked.result.study.registered ∧ checked.result.study.conditioning ≠ .absent ∧
      checked.result.study.preference.MatchesBand checked.result.study.target :=
  checked.study.result_sound

theorem replaySelectedOriginalStudy_selection_refusal (inputs : OriginalStudyInputs) (pin : SourceIndex)
    (manifest : Document) (limits : Limits) {reason : OriginalStudySelectionFailure}
    (refuses : checkOriginalStudySelection inputs pin manifest limits = .error reason) :
    replaySelectedOriginalStudy inputs pin manifest limits = .error (.selection reason) := by
  simp [replaySelectedOriginalStudy, checkSelectedOriginalStudy, refuses, Except.mapError, Except.map,
    Bind.bind, Except.bind]

#print axioms checkSelectedOriginalStudy
#print axioms CheckedSelectedOriginalStudy.result_sources
#print axioms CheckedSelectedOriginalStudy.result_sound
#print axioms replaySelectedOriginalStudy_selection_refusal

end GeoLean.Validation.AssemblageObservation
