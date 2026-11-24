import GeoLean.Coupling.PostfireRunoffRecovery

/-! Retrospective nominal sediment accounting on one closed recovery
support. The selected stock and flux projections refer to one catchment,
mobile storage compartment and sediment fraction in kilograms. -/
namespace GeoLean.Wildfire.R04.RecoverySediment

open GeoLean.General (SourceIndex)
open GeoLean.Coupling

structure Window where
  start : ℚ
  finish : ℚ
  opening : ℚ
  closing : ℚ
  incoming : ℚ
  mobilized : ℚ
  outlet : ℚ
  stabilized : ℚ
  deriving DecidableEq

def Window.Admissible (row : Window) : Prop :=
  row.start < row.finish ∧ 0 ≤ row.opening ∧ 0 ≤ row.closing ∧
    0 ≤ row.incoming ∧ 0 ≤ row.mobilized ∧ 0 ≤ row.outlet ∧ 0 ≤ row.stabilized

instance (row : Window) : Decidable row.Admissible := by
  unfold Window.Admissible
  infer_instance

def Window.storageChange (row : Window) : ℚ := row.closing - row.opening

def Window.input (row : Window) : ℚ := row.incoming + row.mobilized

/-- Use the existing four-role accounting formula on one nominal sediment row. -/
def Window.ledger (row : Window) : PostfireRunoffRecovery.Row :=
  ⟨row.start, row.finish, row.input, row.outlet, row.stabilized, row.storageChange⟩

def Window.residual (row : Window) : ℚ := row.ledger.residual

def follows (time stock finish finalStock : ℚ) : List Window → Bool
  | [] => decide (time = finish ∧ stock = finalStock)
  | row :: rest =>
    decide (row.start = time ∧ row.opening = stock ∧ row.Admissible) &&
      follows row.finish row.closing finish finalStock rest

theorem follows_storage_telescopes {rows : List Window} {time stock finish finalStock : ℚ}
    (linked : follows time stock finish finalStock rows = true) :
    (rows.map Window.storageChange).sum = finalStock - stock := by
  induction rows generalizing time stock with
  | nil =>
    have same : stock = finalStock := (of_decide_eq_true linked).2
    simp [same]
  | cons row rest ih =>
    have conditions : (row.start = time ∧ row.opening = stock ∧ row.Admissible) ∧
        follows row.finish row.closing finish finalStock rest = true := by
      simpa only [follows, Bool.and_eq_true, decide_eq_true_eq] using linked
    have suffix := ih conditions.2
    simp only [List.map_cons, List.sum_cons, Window.storageChange]
    rw [conditions.1.2.1]
    linear_combination suffix

theorem sum_residual_balance (rows : List Window) :
    (rows.map Window.residual).sum =
      (rows.map Window.input).sum - (rows.map Window.outlet).sum - (rows.map Window.stabilized).sum -
        (rows.map Window.storageChange).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons, Window.residual, Window.ledger,
      PostfireRunoffRecovery.Row.residual] at *
    linear_combination ih

structure WindowReport where
  start : ℚ
  finish : ℚ
  outlet : ℚ
  residual : ℚ
  withinTolerance : Bool
  deriving DecidableEq

def Window.summarize (row : Window) (tolerance : ℚ) : WindowReport :=
  ⟨row.start, row.finish, row.outlet, row.residual, decide (|row.residual| ≤ tolerance)⟩

structure Report where
  windows : List WindowReport
  totalOutlet : ℚ
  horizonResidual : ℚ
  horizonWithinTolerance : Bool
  allWindowsWithinTolerance : Bool
  deriving DecidableEq

def summarize (rows : List Window) (tolerance : ℚ) : Report :=
  let windows := rows.map (fun row => row.summarize tolerance)
  let total := (rows.map Window.residual).sum
  ⟨windows, (rows.map Window.outlet).sum, total, decide (|total| ≤ tolerance),
    windows.all WindowReport.withinTolerance⟩

structure Origins where
  chart : SourceIndex
  roster : SourceIndex
  stocks : SourceIndex
  fluxes : SourceIndex
  report : SourceIndex
  catchment : String
  fraction : String
  start : ℚ
  finish : ℚ
  initialStock : ℚ
  finalStock : ℚ
  deriving DecidableEq

structure Selection where
  origins : Origins
  rows : List Window
  tolerance : ℚ
  report : Report
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  (selected.origins.catchment ≠ "" ∧ selected.origins.fraction ≠ "" ∧
    selected.origins.start < selected.origins.finish ∧ selected.rows ≠ [] ∧ 0 ≤ selected.tolerance) ∧
  follows selected.origins.start selected.origins.initialStock selected.origins.finish
    selected.origins.finalStock selected.rows = true ∧
  selected.report = summarize selected.rows selected.tolerance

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

theorem Checked.exact_window_reports {selected received : Selection} (checked : Checked selected received) :
    received.report.windows = selected.rows.map (fun row => row.summarize selected.tolerance) ∧
      received.report.totalOutlet = (selected.rows.map Window.outlet).sum := by
  rw [checked.original, checked.valid.2.2]
  exact ⟨rfl, rfl⟩

theorem Checked.horizon_residual_identity {selected received : Selection} (checked : Checked selected received) :
    received.report.horizonResidual =
      (selected.rows.map Window.input).sum - received.report.totalOutlet -
      (selected.rows.map Window.stabilized).sum -
      (selected.origins.finalStock - selected.origins.initialStock) := by
  rw [checked.original, checked.valid.2.2]
  change (selected.rows.map Window.residual).sum =
    (selected.rows.map Window.input).sum - (selected.rows.map Window.outlet).sum -
    (selected.rows.map Window.stabilized).sum - (selected.origins.finalStock - selected.origins.initialStock)
  rw [sum_residual_balance, follows_storage_telescopes checked.valid.2.1]

theorem Checked.adverse_window_precludes_local_tolerance {selected received : Selection}
    (checked : Checked selected received) {row : Window} (member : row ∈ selected.rows)
    (outside : selected.tolerance < |row.residual|) :
    received.report.allWindowsWithinTolerance = false := by
  rw [checked.original, checked.valid.2.2]
  change ((selected.rows.map (fun window => window.summarize selected.tolerance)).all
    WindowReport.withinTolerance) = false
  apply Bool.eq_false_iff.mpr
  intro all
  have report : row.summarize selected.tolerance ∈
      selected.rows.map (fun window => window.summarize selected.tolerance) :=
    List.mem_map.mpr ⟨row, member, rfl⟩
  exact (not_le_of_gt outside) (of_decide_eq_true (List.all_eq_true.mp all _ report))

#print axioms follows_storage_telescopes
#print axioms sum_residual_balance
#print axioms check_accepts
#print axioms Checked.exact_window_reports
#print axioms Checked.horizon_residual_identity
#print axioms Checked.adverse_window_precludes_local_tolerance

end GeoLean.Wildfire.R04.RecoverySediment
