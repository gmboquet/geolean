import GeoLean.Validation.SharedBiasWorld

/-! Conditional consistency is scoped to every required world. Missing
world inspections remain open and an established conflict persists. -/
namespace GeoLean.Validation.SharedBiasPortfolio

open GeoLean.General (SourceIndex)
open SharedBiasWorld (Registration Slot Outcome)
open SharedSystematicConsistency (realBand Reading)
open Set

structure Inspection (registration : Registration) where
  slots : List Slot
  checked : SharedBiasWorld.Certificate registration slots

structure World where
  registration : Registration
  inspection : Option (Inspection registration)

def World.outcome (world : World) : Outcome :=
  match world.inspection with
  | none => .openOutcome
  | some known => (SharedBiasWorld.report world.registration known.slots).outcome

def decision (worlds : List World) : Outcome :=
  if ∃ world ∈ worlds, world.outcome = .contradictory then .contradictory
  else if 0 < worlds.length ∧ ∀ world ∈ worlds, world.outcome = .conditionalCompatible then .conditionalCompatible
  else .openOutcome

theorem decision_contradictory_iff (worlds : List World) :
    decision worlds = .contradictory ↔ ∃ world ∈ worlds, world.outcome = .contradictory := by
  by_cases conflict : ∃ world ∈ worlds, world.outcome = .contradictory
  · simp [decision, conflict]
  · by_cases proved : 0 < worlds.length ∧ ∀ world ∈ worlds, world.outcome = .conditionalCompatible
    · rw [decision, if_neg conflict, if_pos proved]
      simp [conflict]
    · rw [decision, if_neg conflict, if_neg proved]
      simp [conflict]

theorem decision_compatible_iff (worlds : List World) :
    decision worlds = .conditionalCompatible ↔
      0 < worlds.length ∧ ∀ world ∈ worlds, world.outcome = .conditionalCompatible := by
  constructor
  · intro result
    by_contra contrary
    by_cases conflict : ∃ world ∈ worlds, world.outcome = .contradictory <;>
      simp [decision, conflict, contrary] at result
  · intro complete
    have noConflict : ¬∃ world ∈ worlds, world.outcome = .contradictory := by
      rintro ⟨world, member, conflict⟩
      rw [complete.2 world member] at conflict
      cases conflict
    rw [decision, if_neg noConflict, if_pos complete]

structure Certificate (required : List Registration) (worlds : List World) : Type where
  nonempty : required ≠ []
  unique : (required.map (SourceIndex.digest ∘ Registration.world)).Nodup
  exact_roster : worlds.map World.registration = required

inductive Failure
  | emptyRoster
  | duplicateWorld
  | rosterMismatch
  deriving DecidableEq, Repr

def check (required : List Registration) (worlds : List World) : Except Failure (Certificate required worlds) := do
  if empty : required = [] then throw .emptyRoster else
  if unique : (required.map (SourceIndex.digest ∘ Registration.world)).Nodup then
    if roster : worlds.map World.registration = required then pure ⟨empty, unique, roster⟩
    else throw .rosterMismatch
  else throw .duplicateWorld

theorem Certificate.selected_world {required worlds} (checked : Certificate required worlds)
    (complete : decision worlds = .conditionalCompatible) {registered : Registration}
    (selected : registered ∈ required) :
    ∃ world ∈ worlds, ∃ inspected : Inspection world.registration,
      world.registration = registered ∧ world.inspection = some inspected ∧
      SharedBiasWorld.missing inspected.slots = [] ∧
      ∃ bias ∈ realBand world.registration.calibration.band,
        ∀ reading ∈ (SharedBiasWorld.known inspected.slots).map Prod.snd, reading.Supports bias := by
  obtain ⟨world, present, exact⟩ := List.mem_map.mp (checked.exact_roster.symm ▸ selected)
  have state := ((decision_compatible_iff worlds).mp complete).2 world present
  cases h : world.inspection with
  | none => simp [World.outcome, h] at state
  | some inspection =>
    have adopted := inspection.checked.compatible (by simpa [World.outcome, h] using state)
    exact ⟨world, present, inspection, exact, h, adopted⟩

#print axioms decision_contradictory_iff
#print axioms decision_compatible_iff
#print axioms Certificate.selected_world

end GeoLean.Validation.SharedBiasPortfolio
