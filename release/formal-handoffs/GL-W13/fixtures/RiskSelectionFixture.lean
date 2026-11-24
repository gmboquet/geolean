import GeoLean.Wire.Scientific.Roots.CertificateViews
import GeoLean.Wire.Fields
import GeoLean.EventBounds

namespace GeoLean.W13.RiskSelectionFixture

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Scientific.Roots

abbrev Selection := String × String × Rat

def limits : Limits := {bytes := 8192, depth := 8, nodes := 256, stringChars := 128}

def originalRoster : List UInt8 := (include_str "risk-atoms.json").toUTF8.data.toList
def claimedSelection : List UInt8 := (include_str "selection.json").toUTF8.data.toList

def projectAtom (atom : RiskAtomData) : Selection :=
  (atom.event.raw.digest, atom.bound.raw.digest, atom.failure.value)

def select (atoms : List RiskAtomData) : List Selection :=
  (chooseRiskAtoms atoms).map projectAtom
    |>.mergeSort (fun a b => decide (a.1 ≤ b.1))

inductive Outcome where
  | accepted (kept : List Selection)
  | malformed
  | selectionMismatch
  deriving DecidableEq, Repr

def observe (input claimed : List UInt8) : Outcome :=
  match decodeBytes (array? decodeRiskAtom) input limits,
        decodeBytes (array? decodeRiskAtom) claimed limits with
  | some atoms, some reports =>
    let winners := select atoms
    if winners = reports.map projectAtom ∧ winners = select atoms.reverse then
      .accepted winners
    else .selectionMismatch
  | _, _ => .malformed

def expected : List Selection := [("sha256:6c20a6056af60fa51183f820403762892998183079dd9e017bc6f31a6b2d3cae", "sha256:0101010101010101010101010101010101010101010101010101010101010101", 1/3), ("sha256:f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1f1", "sha256:e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2e2", 1/4)]

theorem original_roster_replays {kept : List Selection}
    (observed : observe originalRoster claimedSelection = .accepted kept) :
    ∃ atoms, decodeBytes (array? decodeRiskAtom) originalRoster limits = some atoms ∧
      kept = select atoms ∧ kept = select atoms.reverse := by
  cases original : decodeBytes (array? decodeRiskAtom) originalRoster limits with
  | none => simp [observe, original] at observed
  | some atoms =>
    cases report : decodeBytes (array? decodeRiskAtom) claimedSelection limits with
    | none => simp [observe, original, report] at observed
    | some claimed =>
      by_cases exactSelection : select atoms = claimed.map projectAtom ∧ select atoms = select atoms.reverse
      · have choice : select atoms = kept := by simpa only [observe, original, report, if_pos exactSelection, Outcome.accepted.injEq] using observed
        exact ⟨atoms, rfl, choice.symm, choice.symm.trans exactSelection.2⟩
      · simp [observe, original, report, exactSelection] at observed

#guard observe originalRoster claimedSelection = .accepted expected
#eval observe originalRoster claimedSelection
#print axioms original_roster_replays

end GeoLean.W13.RiskSelectionFixture
