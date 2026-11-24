import GeoLean.Coupling.ReactionConstitutiveBalance

/-! Passive accounting of paired readings on an original environmental
sample roster. Measurement bounds and matched support come from the
selected environmental records. -/
namespace GeoLean.HAB.R03.ControlCounts

open GeoLean.General (SourceIndex)
open GeoLean.Coupling.ReactionConstitutiveBalance (Band)

inductive Reading where
  | bounded (band : Band)
  | belowDetection (limit : ℚ)
  | missing
  deriving DecidableEq

def Reading.lower : Reading → ℚ
  | .bounded band => band.lower
  | .belowDetection _ | .missing => 0

def Reading.upper : Reading → Option ℚ
  | .bounded band => some band.upper
  | .belowDetection limit => some limit
  | .missing => none

def Reading.Valid : Reading → Prop
  | .bounded band => 0 ≤ band.lower ∧ band.lower ≤ band.upper
  | .belowDetection limit => 0 ≤ limit
  | .missing => True

instance (reading : Reading) : Decidable reading.Valid := by
  cases reading <;> unfold Reading.Valid <;> infer_instance

def Reading.ContainsValue (reading : Reading) (amount : ℚ) : Prop :=
  reading.lower ≤ amount ∧ ∀ upper, reading.upper = some upper → amount ≤ upper

def Reading.canMatch (reading : Reading) (threshold : ℚ) (atLeast : Bool) : Bool :=
  if atLeast then
    match reading.upper with
    | some upper => decide (threshold ≤ upper)
    | none => true
  else decide (reading.lower < threshold)

theorem Reading.canMatch_contains (reading : Reading) {threshold amount : ℚ}
    (contained : reading.ContainsValue amount) :
    reading.canMatch threshold (decide (threshold ≤ amount)) = true := by
  by_cases high : threshold ≤ amount
  · cases upper : reading.upper with
    | none => simp [canMatch, high, upper]
    | some value => simp [canMatch, high, upper, high.trans (contained.2 _ upper)]
  · simp [canMatch, high, contained.1.trans_lt (lt_of_not_ge high)]

structure Criterion where
  bloom : ℚ
  marker : ℚ
  deriving DecidableEq

structure Cell where
  bloom : Bool
  marker : Bool
  deriving DecidableEq

def Cell.all : List Cell := [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

theorem Cell.mem_all (cell : Cell) : cell ∈ all := by
  obtain ⟨outcome, marker⟩ := cell
  cases outcome <;> cases marker <;> decide

structure Row where
  sample : String
  bloom : Reading
  marker : Reading
  deriving DecidableEq

def Row.Admissible (row : Row) : Prop := row.sample ≠ "" ∧ row.bloom.Valid ∧ row.marker.Valid

instance (row : Row) : Decidable row.Admissible := by
  unfold Row.Admissible
  infer_instance

def Row.possibleCells (row : Row) (criterion : Criterion) : List Cell :=
  Cell.all.filter fun cell =>
    row.bloom.canMatch criterion.bloom cell.bloom && row.marker.canMatch criterion.marker cell.marker

theorem Row.physical_pair_possible (row : Row) (criterion : Criterion) {bloom marker : ℚ}
    (bloomValue : row.bloom.ContainsValue bloom) (markerValue : row.marker.ContainsValue marker) :
    (⟨decide (criterion.bloom ≤ bloom), decide (criterion.marker ≤ marker)⟩ : Cell) ∈
      row.possibleCells criterion := by
  refine List.mem_filter.mpr ⟨Cell.mem_all _, ?_⟩
  change (row.bloom.canMatch criterion.bloom (decide (criterion.bloom ≤ bloom)) &&
    row.marker.canMatch criterion.marker (decide (criterion.marker ≤ marker))) = true
  rw [row.bloom.canMatch_contains bloomValue, row.marker.canMatch_contains markerValue]
  rfl

structure CountBand where
  lower : ℕ
  upper : ℕ
  deriving DecidableEq

def CountBand.Contains (band : CountBand) (count : ℕ) : Prop :=
  band.lower ≤ count ∧ count ≤ band.upper

def indicator (condition : Prop) [Decidable condition] : ℕ := if condition then 1 else 0

def countBand (criterion : Criterion) (target : Cell) : List Row → CountBand
  | [] => ⟨0, 0⟩
  | row :: rest =>
    let choices := row.possibleCells criterion
    let suffix := countBand criterion target rest
    ⟨indicator (choices = [target]) + suffix.lower, indicator (target ∈ choices) + suffix.upper⟩

/-- Each row contributes one compatible label on the unchanged original roster. -/
inductive Completion (criterion : Criterion) (target : Cell) : List Row → ℕ → Prop where
  | nil : Completion criterion target [] 0
  | cons {row : Row} {actual : Cell} {rest : List Row} {count : ℕ}
      (allowed : actual ∈ row.possibleCells criterion) (suffix : Completion criterion target rest count) :
      Completion criterion target (row :: rest) (indicator (actual = target) + count)

theorem Completion.enclosed {criterion : Criterion} {target : Cell} {rows : List Row} {count : ℕ}
    (completion : Completion criterion target rows count) :
    (countBand criterion target rows).Contains count := by
  induction completion with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | @cons row actual rest count allowed _ ih =>
    have lower : indicator (row.possibleCells criterion = [target]) ≤ indicator (actual = target) := by
      by_cases only : row.possibleCells criterion = [target]
      · rw [only] at allowed
        simp [indicator, only, List.mem_singleton.mp allowed]
      · simp [indicator, only]
    have upper : indicator (actual = target) ≤ indicator (target ∈ row.possibleCells criterion) := by
      by_cases equal : actual = target
      · subst actual
        simp [indicator, allowed]
      · simp [indicator, equal]
    exact ⟨Nat.add_le_add lower ih.1, Nat.add_le_add upper ih.2⟩

structure Report where
  registeredSamples : ℕ
  cells : List (Cell × CountBand)
  deriving DecidableEq

def summarize (criterion : Criterion) (rows : List Row) : Report :=
  ⟨rows.length, Cell.all.map fun cell => (cell, countBand criterion cell rows)⟩

structure Origins where
  protocol : SourceIndex
  roster : SourceIndex
  bloomReadings : SourceIndex
  markerReadings : SourceIndex
  report : SourceIndex
  support : String
  deriving DecidableEq

structure Selection where
  origins : Origins
  criterion : Criterion
  rows : List Row
  report : Report
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  (selected.origins.support ≠ "" ∧ 0 < selected.criterion.bloom ∧ 0 < selected.criterion.marker ∧
    selected.rows ≠ [] ∧ (selected.rows.map Row.sample).Nodup ∧
    ∀ row ∈ selected.rows, row.Admissible) ∧
  selected.report = summarize selected.criterion selected.rows

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

structure Checked (selected received : Selection) : Type where
  original : received = selected
  valid : selected.Valid

def check (selected received : Selection) : Option (Checked selected received) :=
  if valid : received = selected ∧ selected.Valid then some ⟨valid.1, valid.2⟩ else none

theorem check_accepts (selected received : Selection) :
    (check selected received).isSome = true ↔ received = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

theorem Checked.cell_count_enclosed {selected received : Selection} (checked : Checked selected received)
    {target : Cell} {count : ℕ} (completion : Completion selected.criterion target selected.rows count) :
    received.report.registeredSamples = selected.rows.length ∧
      (target, countBand selected.criterion target selected.rows) ∈ received.report.cells ∧
      (countBand selected.criterion target selected.rows).Contains count := by
  rw [checked.original, checked.valid.2]
  exact ⟨rfl, List.mem_map.mpr ⟨target, Cell.mem_all target, rfl⟩, completion.enclosed⟩

#print axioms Reading.canMatch_contains
#print axioms Row.physical_pair_possible
#print axioms Completion.enclosed
#print axioms check_accepts
#print axioms Checked.cell_count_enclosed

end GeoLean.HAB.R03.ControlCounts
