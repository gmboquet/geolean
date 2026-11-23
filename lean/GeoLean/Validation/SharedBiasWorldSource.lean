import GeoLean.Validation.SharedBiasOriginals
import GeoLean.Validation.SharedBiasPortfolio

/-! Open the exact original world context and each required measured
reading. A missing original occupies its original registered slot. -/
namespace GeoLean.Validation.SharedBiasWorldSource

open GeoLean.Wire (Limits)
open GeoLean.General (SourceIndex)
open SharedBiasOriginals

structure Selection where
  scope : Scope
  calibration : SourceIndex
  readings : List ReadingPins
  deriving DecidableEq

structure Originals where
  world : Document
  group : Document
  unit : Document
  calibration : Document
  readings : List (Option ReadingOriginals)

def Selection.BindsContext (selected : Selection) (originals : Originals) : Prop :=
  originals.world.Binds selected.scope.world ∧ originals.group.Binds selected.scope.group ∧
    originals.unit.Binds selected.scope.unit ∧
    [selected.scope.world.digest, selected.scope.group.digest, selected.scope.unit.digest,
      selected.calibration.digest].Nodup

instance (selected : Selection) (originals : Originals) : Decidable (selected.BindsContext originals) := by
  unfold Selection.BindsContext
  infer_instance

inductive Reopened (scope : Scope) (calibration : SourceIndex) (limits : Limits) (bits : ℕ)
  | absent (selected : ReadingPins)
  | present (selected : ReadingPins) (originals : ReadingOriginals)
      (checked : ReadingCertificate scope calibration selected originals limits bits)

def Reopened.selection : Reopened scope calibration limits bits → ReadingPins
  | .absent selected | .present selected _ _ => selected

def Reopened.slot : Reopened scope calibration limits bits → SharedBiasWorld.Slot
  | .absent selected => ⟨selected.observed, none⟩
  | .present _ _ checked => checked.slot

def Selection.registration (selected : Selection) (bias : SharedBiasWitness.Constraint) :
    SharedBiasWorld.Registration :=
  ⟨selected.scope.world, selected.scope.group, bias, selected.readings.map ReadingPins.observed⟩

private abbrev OpenedRows (selected : Selection) (limits : Limits) (bits : ℕ) :=
  {rows : List (Reopened selected.scope selected.calibration limits bits) //
    rows.map Reopened.selection = selected.readings}

structure Certificate (selected : Selection) (originals : Originals) (limits : Limits) (bits : ℕ) where
  context : selected.BindsContext originals
  calibration : CalibrationCertificate selected.scope selected.calibration originals.calibration limits bits
  rows : OpenedRows selected limits bits
  inspected : SharedBiasWorld.Certificate (selected.registration calibration.constraint)
    (rows.val.map Reopened.slot)

def Certificate.world {selected originals limits bits} (checked : Certificate selected originals limits bits) :
    SharedBiasPortfolio.World :=
  ⟨selected.registration checked.calibration.constraint, some ⟨checked.rows.val.map Reopened.slot, checked.inspected⟩⟩

inductive Failure
  | contextMismatch
  | calibrationRejected (reason : SharedBiasOriginals.Failure)
  | readingCountMismatch
  | readingRejected (reason : SharedBiasOriginals.Failure)
  | worldRejected (reason : SharedBiasWorld.Failure)
  deriving DecidableEq, Repr

private def reopenSlot (scope : Scope) (calibration : SourceIndex) (limits : Limits) (bits : ℕ)
    (selected : ReadingPins) (provided : Option ReadingOriginals) :
    Except Failure {row : Reopened scope calibration limits bits // row.selection = selected} := do
  match provided with
  | none => pure ⟨.absent selected, rfl⟩
  | some originals =>
    let checked ← (reopenReading scope calibration selected originals limits bits).mapError .readingRejected
    pure ⟨.present selected originals checked, rfl⟩

private def reopenSlots (scope : Scope) (calibration : SourceIndex) (limits : Limits) (bits : ℕ) :
    (required : List ReadingPins) → List (Option ReadingOriginals) →
      Except Failure {rows : List (Reopened scope calibration limits bits) // rows.map Reopened.selection = required}
  | [], [] => pure ⟨[], rfl⟩
  | selected :: rest, provided :: other => do
    let head ← reopenSlot scope calibration limits bits selected provided
    let tail ← reopenSlots scope calibration limits bits rest other
    pure ⟨head.val :: tail.val, by simp [head.property, tail.property]⟩
  | _, _ => throw .readingCountMismatch

def replay (selected : Selection) (originals : Originals) (limits : Limits) (bits : ℕ) :
    Except Failure (Certificate selected originals limits bits) := do
  if context : selected.BindsContext originals then
    let calibration ← (reopenCalibration selected.scope selected.calibration originals.calibration limits bits).mapError
      .calibrationRejected
    let rows ← reopenSlots selected.scope selected.calibration limits bits selected.readings originals.readings
    let world ← (SharedBiasWorld.check (selected.registration calibration.constraint)
      (rows.val.map Reopened.slot)).mapError .worldRejected
    return ⟨context, calibration, rows, world⟩
  else throw .contextMismatch

theorem Certificate.retained_reading {selected originals limits bits} (checked : Certificate selected originals limits bits)
    {reading : ReadingPins} (registered : reading ∈ selected.readings) :
    ∃ opened ∈ checked.rows.val, opened.selection = reading := by
  exact List.mem_map.mp (checked.rows.property.symm ▸ registered)

#print axioms Certificate.retained_reading

end GeoLean.Validation.SharedBiasWorldSource
