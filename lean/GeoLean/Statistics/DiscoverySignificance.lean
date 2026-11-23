import GeoLean.Statistics.InferenceTarget

/-! Frozen hypothesis, search and exposure roles for discovery evidence. -/
namespace GeoLean.Statistics.DiscoverySignificance

open GeoLean.General (SourceIndex)

structure Originals where
  experiment : SourceIndex
  candidate : SourceIndex
  nullHypothesis : SourceIndex
  alternative : SourceIndex
  statistic : SourceIndex
  nuisanceClass : SourceIndex
  dependence : SourceIndex
  calibration : SourceIndex
  deriving DecidableEq

inductive TailDirection where
  | upper
  | lower
  | twoSided
  deriving DecidableEq

structure Cell where
  original : SourceIndex
  event : SourceIndex
  test : SourceIndex
  direction : TailDirection
  threshold : ℚ
  deriving DecidableEq

inductive Scope where
  | local (cell : SourceIndex)
  | global
  deriving DecidableEq

inductive Mode where
  | expected (design simulator alternativeLaw : SourceIndex)
  | observed (measurement acquisition release : SourceIndex) (releasedAt : ℕ)
  deriving DecidableEq

def Mode.ExposureAllowed (mode : Mode) (frozenAt openedAt : ℕ) : Prop :=
  frozenAt < openedAt ∧
    match mode with
    | .expected .. => True
    | .observed _ _ _ releasedAt => releasedAt ≤ openedAt

instance (mode : Mode) (frozenAt openedAt : ℕ) : Decidable (mode.ExposureAllowed frozenAt openedAt) := by
  cases mode <;> unfold Mode.ExposureAllowed <;> infer_instance

structure Declaration where
  originals : Originals
  searchRoster : SourceIndex
  cells : List Cell
  scope : Scope
  mode : Mode
  frozenAt : ℕ
  alpha : ℚ
  deriving DecidableEq

def Declaration.selectedCells (request : Declaration) : List Cell :=
  match request.scope with
  | .local original => request.cells.filter (fun cell => decide (cell.original = original))
  | .global => request.cells

def Declaration.Valid (request : Declaration) : Prop :=
  request.selectedCells ≠ [] ∧ (request.cells.map Cell.original).Nodup ∧ 0 ≤ request.alpha ∧ request.alpha ≤ 1

instance (request : Declaration) : Decidable request.Valid := by
  unfold Declaration.Valid
  infer_instance

theorem Declaration.selected_local_cell_is_enrolled {request : Declaration} {original : SourceIndex}
    (localScope : request.scope = .local original) {cell : Cell} (selected : cell ∈ request.selectedCells) :
    cell ∈ request.cells ∧ cell.original = original := by
  unfold Declaration.selectedCells at selected
  rw [localScope] at selected
  exact (List.mem_filter.mp selected).imp_right of_decide_eq_true

theorem Declaration.local_scope_has_one_exact_cell {request : Declaration} (valid : request.Valid)
    {original : SourceIndex} (localScope : request.scope = .local original) :
    ∃! cell, cell ∈ request.cells ∧ cell.original = original := by
  obtain ⟨cell, present⟩ := List.exists_mem_of_ne_nil request.selectedCells valid.1
  have registered := request.selected_local_cell_is_enrolled localScope present
  refine ⟨cell, registered, ?_⟩
  intro other unique
  exact List.inj_on_of_nodup_map valid.2.1 unique.1 registered.1 (unique.2.trans registered.2.symm)

inductive Disposition where
  | computed (output : SourceIndex) (statistic : ℚ)
  | unavailable (reason : SourceIndex)
  deriving DecidableEq

structure Row where
  cell : Cell
  capture : SourceIndex
  openedAt : ℕ
  availableAt : ℕ
  disposition : Disposition
  deriving DecidableEq

def Row.Available (row : Row) (firstOpen decisionTime : ℕ) : Prop :=
  firstOpen ≤ row.openedAt ∧ row.openedAt ≤ row.availableAt ∧ row.availableAt ≤ decisionTime

instance (row : Row) (opened decision : ℕ) : Decidable (row.Available opened decision) := by
  unfold Row.Available
  infer_instance

structure Run where
  selected : Declaration
  original : SourceIndex
  exposed : Mode
  firstOpen : ℕ
  finished : ℕ
  rows : List Row
  deriving DecidableEq

def Run.Valid (run : Run) (requested : Declaration) : Prop :=
  run.selected = requested ∧ run.exposed = requested.mode ∧ run.rows.map Row.cell = requested.selectedCells ∧
    requested.mode.ExposureAllowed requested.frozenAt run.firstOpen ∧
    run.firstOpen ≤ run.finished ∧ (run.rows.map Row.capture).Nodup ∧
    ∀ row ∈ run.rows, row.Available run.firstOpen run.finished

instance (run : Run) (requested : Declaration) : Decidable (run.Valid requested) := by
  unfold Run.Valid
  infer_instance

theorem Run.global_retains_the_entire_registered_search {run : Run} {requested : Declaration}
    (verified : run.Valid requested) (global : requested.scope = .global) :
    run.rows.map Row.cell = requested.cells := by
  have retained := verified.2.2.1
  simpa only [Declaration.selectedCells, global] using retained

theorem Run.observed_release_precedes_every_selected_row {run : Run} {requested : Declaration}
    (verified : run.Valid requested) {measurement acquisition release : SourceIndex} {releasedAt : ℕ}
    (observed : requested.mode = .observed measurement acquisition release releasedAt)
    {row : Row} (retained : row ∈ run.rows) :
    requested.frozenAt < row.openedAt ∧ releasedAt ≤ row.openedAt ∧ row.availableAt ≤ run.finished := by
  have exposure := verified.2.2.2.1
  rw [observed] at exposure
  have chronology := verified.2.2.2.2.2.2 row retained
  exact ⟨exposure.1.trans_le chronology.1, exposure.2.trans chronology.1, chronology.2.2⟩

theorem Run.expected_cannot_satisfy_observed_exposure {run : Run} {requested : Declaration}
    (verified : run.Valid requested) {design simulator law measurement acquisition release : SourceIndex} {time : ℕ}
    (anticipated : run.exposed = .expected design simulator law)
    (actual : requested.mode = .observed measurement acquisition release time) : False := by
  have same := anticipated.symm.trans (verified.2.1.trans actual)
  cases same

#print axioms Declaration.selected_local_cell_is_enrolled
#print axioms Declaration.local_scope_has_one_exact_cell
#print axioms Run.global_retains_the_entire_registered_search
#print axioms Run.observed_release_precedes_every_selected_row
#print axioms Run.expected_cannot_satisfy_observed_exposure

end GeoLean.Statistics.DiscoverySignificance
