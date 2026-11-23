import GeoLean.Validation.DatedControlHorizonSource

/-! Reopen each registered contact on the same archive and coordinate
used for the dated controls. The signed gap retains the surveyed sides. -/
namespace GeoLean.Validation.DatedControls

open SharedBiasOriginals (Document)
open SharedSystematicConsistency (realBand)

structure ContactOriginals where
  name : String
  shallower : Document
  deeper : Document

structure CheckedContactAt (scope : StudyScope) (archive : Document) (parameter : ℚ) where
  registered : RegisteredContact
  originals : ContactOriginals
  exact_name : originals.name = registered.name
  checked : CheckedContact scope registered archive originals.shallower originals.deeper
  supported : checked.first.projected.parameterSupport.1 ≤ parameter ∧
    parameter ≤ checked.first.projected.parameterSupport.2

def CheckedContactAt.gapYears {scope archive parameter} (contact : CheckedContactAt scope archive parameter) : ℚ :=
  atCalibration contact.checked.second.projected.coefficients parameter -
    atCalibration contact.checked.first.projected.coefficients parameter

theorem CheckedContactAt.gap_exact {scope archive parameter} (contact : CheckedContactAt scope archive parameter) :
    (contact.gapYears : ℝ) =
      atCalibrationReal contact.checked.second.projected.coefficients parameter -
        atCalibrationReal contact.checked.first.projected.coefficients parameter := by
  simp only [CheckedContactAt.gapYears, atCalibration, atCalibrationReal, Rat.cast_sub, Rat.cast_add, Rat.cast_mul]

private theorem CheckedContactAt.real_support {scope archive parameter}
    (contact : CheckedContactAt scope archive parameter) :
    (parameter : ℝ) ∈ realBand contact.checked.first.projected.parameterSupport :=
  ⟨by exact_mod_cast contact.supported.1, by exact_mod_cast contact.supported.2⟩

theorem CheckedContactAt.hiatus_at {scope archive parameter} (contact : CheckedContactAt scope archive parameter)
    (kind : contact.registered.kind = .hiatus) : 0 < contact.gapYears := by
  have ordered := contact.checked.hiatus_order contact.real_support kind
  have positive : (0 : ℝ) < (contact.gapYears : ℝ) := by
    rw [contact.gap_exact]
    exact sub_pos.mpr ordered
  exact_mod_cast positive

theorem CheckedContactAt.continuous_at {scope archive parameter}
    (contact : CheckedContactAt scope archive parameter) (kind : contact.registered.kind = .continuous) :
    contact.gapYears = 0 := by
  let source : Contact := ⟨contact.checked.first.projected, contact.checked.second.projected⟩
  have accepted := contact.checked.gap
  rw [kind] at accepted
  have continuous : source.gap = (0, 0) := accepted.2
  have dated := source.gap_sound contact.real_support
  rw [continuous, ← contact.gap_exact] at dated
  have exactGap : (contact.gapYears : ℝ) = 0 := le_antisymm
    (by simpa [realBand] using dated.2) (by simpa [realBand] using dated.1)
  exact_mod_cast exactGap

structure CheckedContacts (scope : StudyScope) (archive : Document) (parameter : ℚ)
    (registered : List RegisteredContact) (originals : List ContactOriginals) where
  results : List (CheckedContactAt scope archive parameter)
  exact_registered : results.map CheckedContactAt.registered = registered
  exact_originals : results.map CheckedContactAt.originals = originals

inductive ContactReplayFailure
  | rosterMismatch
  | wrongName (expected actual : String)
  | horizon (name : String) (reason : HorizonFailure)
  | outsideArchive (name : String)
  deriving DecidableEq, Repr

def checkRegisteredContacts (scope : StudyScope) (archive : Document) (parameter : ℚ) :
    (registered : List RegisteredContact) → (originals : List ContactOriginals) →
      Except ContactReplayFailure (CheckedContacts scope archive parameter registered originals)
  | [], [] => .ok ⟨[], rfl, rfl⟩
  | contact :: registered, input :: originals => do
    if name : input.name = contact.name then
      let checked ← (checkContact scope contact archive input.shallower input.deeper).mapError (.horizon contact.name)
      let support := checked.first.projected.parameterSupport
      if supported : support.1 ≤ parameter ∧ parameter ≤ support.2 then
        let remaining ← checkRegisteredContacts scope archive parameter registered originals
        return ⟨⟨contact, input, name, checked, supported⟩ :: remaining.results,
          congrArg (contact :: ·) remaining.exact_registered,
          congrArg (input :: ·) remaining.exact_originals⟩
      else .error (.outsideArchive contact.name)
    else .error (.wrongName contact.name input.name)
  | _, _ => .error .rosterMismatch

#print axioms CheckedContactAt.gap_exact
#print axioms CheckedContactAt.hiatus_at
#print axioms CheckedContactAt.continuous_at

end GeoLean.Validation.DatedControls
