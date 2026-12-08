import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! Exact finite-volume water-inventory bookkeeping for a two-dimensional
rainfall/runoff grid. A row carries its west/east face fluxes and each cell's
south/north flux, rainfall source and integrated depth change. Local residuals
must be checked against a selected numerical step. The mesh theorem requires
the transverse face-cancellation receipt supplied by the caller; it does not
identify an arbitrary solver with this update or bound discretization error. -/

namespace GeoLean.Dynamics.ShallowWaterRainfallBalance

structure CellLedger where
  east : ℚ
  south : ℚ
  north : ℚ
  rain : ℚ
  infiltration : ℚ
  change : ℚ
  deriving DecidableEq, Repr

private def lastEast (west : ℚ) : List CellLedger → ℚ
  | [] => west
  | cell :: rest => lastEast cell.east rest

/-- Signed cell residual for an integrated depth balance. Face fluxes and
rainfall have coherent units of depth-change per time after cell-area scaling. -/
def residuals (duration west : ℚ) : List CellLedger → List ℚ
  | [] => []
  | cell :: rest =>
      (cell.change - duration *
        (west - cell.east + cell.south - cell.north +
         cell.rain - cell.infiltration)) ::
      residuals duration cell.east rest

def rowChange (cells : List CellLedger) : ℚ := (cells.map CellLedger.change).sum
def rowSouth (cells : List CellLedger) : ℚ := (cells.map CellLedger.south).sum
def rowNorth (cells : List CellLedger) : ℚ := (cells.map CellLedger.north).sum
def rowRain (cells : List CellLedger) : ℚ := (cells.map CellLedger.rain).sum
def rowInfiltration (cells : List CellLedger) : ℚ :=
  (cells.map CellLedger.infiltration).sum

theorem residuals_sum (duration west : ℚ) (cells : List CellLedger) :
    (residuals duration west cells).sum =
      rowChange cells - duration *
        (west - lastEast west cells + rowSouth cells - rowNorth cells +
         rowRain cells - rowInfiltration cells) := by
  induction cells generalizing west with
  | nil => simp [residuals, rowChange, rowSouth, rowNorth, rowRain,
                 rowInfiltration, lastEast]
  | cons cell rest ih =>
      simp only [residuals, lastEast, List.sum_cons, rowChange, rowSouth,
        rowNorth, rowRain, rowInfiltration, List.map_cons, ih]
      ring

theorem row_balance_of_zero_residuals (duration west : ℚ) (cells : List CellLedger)
    (zero : ∀ residual ∈ residuals duration west cells, residual = 0) :
    rowChange cells = duration *
      (west - lastEast west cells + rowSouth cells - rowNorth cells +
       rowRain cells - rowInfiltration cells) := by
  have sumZero : ∀ values : List ℚ,
      (∀ value ∈ values, value = 0) → values.sum = 0 := by
    intro values
    induction values with
    | nil => simp
    | cons value rest ih =>
        intro all
        rw [List.sum_cons, all value (List.mem_cons_self),
          ih (fun x member => all x (List.mem_cons_of_mem _ member))]
        simp
  have h := sumZero _ zero
  rw [residuals_sum] at h
  exact sub_eq_zero.mp h

structure RowLedger where
  west : ℚ
  cells : List CellLedger
  deriving DecidableEq, Repr

def RowLedger.change (row : RowLedger) : ℚ := rowChange row.cells
def RowLedger.xNet (row : RowLedger) : ℚ := row.west - lastEast row.west row.cells
def RowLedger.yNet (row : RowLedger) : ℚ := rowSouth row.cells - rowNorth row.cells
def RowLedger.rain (row : RowLedger) : ℚ := rowRain row.cells
def RowLedger.infiltration (row : RowLedger) : ℚ := rowInfiltration row.cells

def sumRows (rows : List RowLedger) (field : RowLedger → ℚ) : ℚ :=
  (rows.map field).sum

theorem mesh_balance_of_zero_local_residuals (duration southBoundary northBoundary : ℚ)
    (rows : List RowLedger)
    (zero : ∀ row ∈ rows,
      ∀ residual ∈ residuals duration row.west row.cells, residual = 0)
    (transverseCancellation :
      sumRows rows RowLedger.yNet = southBoundary - northBoundary) :
    sumRows rows RowLedger.change = duration *
      (sumRows rows RowLedger.xNet + southBoundary - northBoundary +
       sumRows rows RowLedger.rain - sumRows rows RowLedger.infiltration) := by
  have allRows : sumRows rows RowLedger.change = duration *
      (sumRows rows RowLedger.xNet + sumRows rows RowLedger.yNet +
       sumRows rows RowLedger.rain - sumRows rows RowLedger.infiltration) := by
    clear transverseCancellation
    induction rows with
    | nil => simp [sumRows]
    | cons row rest ih =>
        have hrow := row_balance_of_zero_residuals duration row.west row.cells
          (zero row (List.mem_cons_self))
        have hrest := ih (fun selected member =>
          zero selected (List.mem_cons_of_mem _ member))
        simp only [sumRows, List.map_cons, List.sum_cons] at hrest ⊢
        simp only [RowLedger.change, RowLedger.xNet, RowLedger.yNet,
          RowLedger.rain, RowLedger.infiltration] at ⊢
        rw [hrow, hrest]
        ring
  rw [transverseCancellation] at allRows
  convert allRows using 1 <;> ring

#print axioms residuals_sum
#print axioms row_balance_of_zero_residuals
#print axioms mesh_balance_of_zero_local_residuals

end GeoLean.Dynamics.ShallowWaterRainfallBalance
