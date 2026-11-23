import GeoLean.Validation.SharedBiasWitness

/-! A retained world either has a verified contradiction, an incomplete
set of readings, or a shared bias compatible with the adopted premises. -/
namespace GeoLean.Validation.SharedBiasWorld

open GeoLean.General (SourceIndex)
open SharedSystematicConsistency
open SharedBiasWitness (Constraint Extremes selected)

structure Registration where
  world : SourceIndex
  group : SourceIndex
  calibration : Constraint
  required : List SourceIndex
  deriving DecidableEq

structure Slot where
  source : SourceIndex
  reading : Option Reading
  deriving DecidableEq

def known (slots : List Slot) : List (SourceIndex × Reading) :=
  slots.filterMap fun slot => slot.reading.map (slot.source, ·)

def missing (slots : List Slot) : List SourceIndex :=
  slots.filterMap fun slot => if slot.reading.isNone then some slot.source else none

inductive Outcome
  | contradictory
  | openOutcome
  | conditionalCompatible
  deriving DecidableEq, Repr

structure Report where
  bounds : Extremes
  missing : List SourceIndex
  outcome : Outcome
  deriving DecidableEq

def outcome (bounds : Extremes) (absent : List SourceIndex) : Outcome :=
  if bounds.band.2 < bounds.band.1 then .contradictory
  else if absent = [] then .conditionalCompatible
  else .openOutcome

def report (registered : Registration) (slots : List Slot) : Report :=
  let bounds := selected registered.calibration (known slots)
  let absent := missing slots
  ⟨bounds, absent, outcome bounds absent⟩

theorem outcome_contradictory_iff (bounds : Extremes) (absent : List SourceIndex) :
    outcome bounds absent = .contradictory ↔ bounds.band.2 < bounds.band.1 := by
  by_cases conflict : bounds.band.2 < bounds.band.1
  · simp [outcome, conflict]
  · by_cases complete : absent = [] <;> simp [outcome, conflict, complete]

theorem outcome_compatible_iff (bounds : Extremes) (absent : List SourceIndex) :
    outcome bounds absent = .conditionalCompatible ↔ bounds.band.1 ≤ bounds.band.2 ∧ absent = [] := by
  by_cases conflict : bounds.band.2 < bounds.band.1
  · simp [outcome, conflict, not_le_of_gt conflict]
  · simp [outcome, conflict, le_of_not_gt conflict]

theorem outcome_open_iff (bounds : Extremes) (absent : List SourceIndex) :
    outcome bounds absent = .openOutcome ↔ bounds.band.1 ≤ bounds.band.2 ∧ absent ≠ [] := by
  by_cases conflict : bounds.band.2 < bounds.band.1
  · simp [outcome, conflict, not_le_of_gt conflict]
  · by_cases complete : absent = [] <;> simp [outcome, conflict, le_of_not_gt conflict, complete]

structure Certificate (registered : Registration) (slots : List Slot) : Type where
  nonempty : registered.required ≠ []
  unique : (registered.required.map SourceIndex.digest).Nodup
  exact_roster : slots.map Slot.source = registered.required
  ordered_calibration : registered.calibration.band.1 ≤ registered.calibration.band.2
  valid_readings : ∀ row ∈ (known slots).map Prod.snd, row.Valid

inductive Failure
  | emptyRoster
  | duplicateSource
  | rosterMismatch
  | invalidCalibration
  | invalidReading
  deriving DecidableEq, Repr

def check (registered : Registration) (slots : List Slot) : Except Failure (Certificate registered slots) := do
  if empty : registered.required = [] then throw .emptyRoster else
  if distinct : (registered.required.map SourceIndex.digest).Nodup then
    if roster : slots.map Slot.source = registered.required then
      if calibration : registered.calibration.band.1 ≤ registered.calibration.band.2 then
        if readings : ∀ row ∈ (known slots).map Prod.snd, row.Valid then
          pure ⟨empty, distinct, roster, calibration, readings⟩
        else throw .invalidReading
      else throw .invalidCalibration
    else throw .rosterMismatch
  else throw .duplicateSource

theorem Certificate.contradiction {registered slots} (checked : Certificate registered slots)
    (refused : (report registered slots).outcome = .contradictory) :
    ¬∃ bias ∈ realBand registered.calibration.band, ∀ row ∈ (known slots).map Prod.snd, row.Supports bias := by
  have strict := (outcome_contradictory_iff (report registered slots).bounds (missing slots)).mp refused
  change (selected registered.calibration (known slots)).band.2 <
    (selected registered.calibration (known slots)).band.1 at strict
  rw [SharedBiasWitness.selected_band] at strict
  exact (SharedBiasIntersection.contradiction_iff _ _ checked.valid_readings).mpr strict

theorem Certificate.compatible {registered slots} (checked : Certificate registered slots)
    (verified : (report registered slots).outcome = .conditionalCompatible) :
    missing slots = [] ∧
      ∃ bias ∈ realBand registered.calibration.band, ∀ row ∈ (known slots).map Prod.snd, row.Supports bias := by
  have ⟨ordered, complete⟩ := (outcome_compatible_iff (report registered slots).bounds (missing slots)).mp verified
  change (selected registered.calibration (known slots)).band.1 ≤
    (selected registered.calibration (known slots)).band.2 at ordered
  rw [SharedBiasWitness.selected_band] at ordered
  exact ⟨complete, (SharedBiasIntersection.feasible_iff _ _ checked.valid_readings).mpr ordered⟩

#print axioms outcome_open_iff
#print axioms Certificate.contradiction
#print axioms Certificate.compatible

end GeoLean.Validation.SharedBiasWorld
