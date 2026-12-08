import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-!
# Boundary-aware finite-volume mass ledger on a rectangular row grid

`before` is cell-integrated mass or volume. Face terms and `externalSource`
are per-time transfers in the same inventory unit. Each horizontal internal
face is represented once as one cell's `eastOut` and the next cell's incoming
flux. Vertical face matching is a separate physical/domain premise; it is
never inferred from the conservation equation alone.
-/

namespace GeoLean.Continuum.RectangularFiniteVolumeMass

structure Cell where
  before : ℚ
  eastOut : ℚ
  southIn : ℚ
  northOut : ℚ
  externalSource : ℚ
  deriving DecidableEq, Repr

structure Row where
  westIn : ℚ
  cells : List Cell
  deriving DecidableEq, Repr

def lastEast (west : ℚ) : List Cell → ℚ
  | [] => west
  | cell :: rest => lastEast cell.eastOut rest

/-- The cell-integrated explicit finite-volume continuity update. -/
def stepRow (duration incoming : ℚ) : List Cell → List ℚ
  | [] => []
  | cell :: rest =>
      (cell.before + duration *
        (incoming - cell.eastOut + cell.southIn - cell.northOut +
         cell.externalSource)) :: stepRow duration cell.eastOut rest

def rowBefore (cells : List Cell) : ℚ := (cells.map Cell.before).sum
def rowSouth (cells : List Cell) : ℚ := (cells.map Cell.southIn).sum
def rowNorth (cells : List Cell) : ℚ := (cells.map Cell.northOut).sum
def rowSource (cells : List Cell) : ℚ := (cells.map Cell.externalSource).sum

theorem row_balance (duration incoming : ℚ) (cells : List Cell) :
    (stepRow duration incoming cells).sum = rowBefore cells + duration *
      (incoming - lastEast incoming cells + rowSouth cells - rowNorth cells +
       rowSource cells) := by
  induction cells generalizing incoming with
  | nil =>
      simp [stepRow, rowBefore, rowSouth, rowNorth, rowSource, lastEast]
  | cons cell rest ih =>
      simp only [stepRow, lastEast, List.sum_cons, rowBefore, rowSouth,
        rowNorth, rowSource, List.map_cons, ih]
      ring

def gridAfter (duration : ℚ) (rows : List Row) : ℚ :=
  (rows.map fun row => (stepRow duration row.westIn row.cells).sum).sum
def gridBefore (rows : List Row) : ℚ :=
  (rows.map fun row => rowBefore row.cells).sum
def westBoundary (rows : List Row) : ℚ :=
  (rows.map Row.westIn).sum
def eastBoundary (rows : List Row) : ℚ :=
  (rows.map fun row => lastEast row.westIn row.cells).sum
def southFlux (rows : List Row) : ℚ :=
  (rows.map fun row => rowSouth row.cells).sum
def northFlux (rows : List Row) : ℚ :=
  (rows.map fun row => rowNorth row.cells).sum
def externalSource (rows : List Row) : ℚ :=
  (rows.map fun row => rowSource row.cells).sum

/-- Horizontal faces cancel by construction. The vertical net remains visible
until a separately justified interface/boundary relation is supplied. -/
theorem grid_balance (duration : ℚ) (rows : List Row) :
    gridAfter duration rows = gridBefore rows + duration *
      (westBoundary rows - eastBoundary rows +
       (southFlux rows - northFlux rows) + externalSource rows) := by
  induction rows with
  | nil =>
      simp [gridAfter, gridBefore, westBoundary, eastBoundary, southFlux,
        northFlux, externalSource]
  | cons row rest ih =>
      simp only [gridAfter, gridBefore, westBoundary, eastBoundary,
        southFlux, northFlux, externalSource, List.map_cons, List.sum_cons]
      have h := ih
      unfold gridAfter gridBefore westBoundary eastBoundary southFlux northFlux
        externalSource at h
      rw [row_balance, h]
      ring

/-- The total inventory follows boundary and external source fluxes once
the vertical face-matching contract has been established for this grid. -/
theorem boundary_source_balance (duration netVerticalBoundary : ℚ)
    (rows : List Row)
    (verticalFaceContract :
      southFlux rows - northFlux rows = netVerticalBoundary) :
    gridAfter duration rows = gridBefore rows + duration *
      (westBoundary rows - eastBoundary rows +
       netVerticalBoundary + externalSource rows) := by
  rw [grid_balance, verticalFaceContract]

#print axioms row_balance
#print axioms grid_balance
#print axioms boundary_source_balance

end GeoLean.Continuum.RectangularFiniteVolumeMass
