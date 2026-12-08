import GeoLean.Continuum.RectangularFiniteVolumeMass

/-!
# AI150 shallow-water continuity: a finite-volume mass consequence

The retained DiffSWE2d preprint, physical PDF page 2, Section 2.1, Eq. (1)
states `∂ₜh + ∂ₓqₓ + ∂ᵧqᵧ = Sₕ`; Eq. (4) gives its conservative form.
The paper specifies a uniform Cartesian grid and a mass source including
rainfall and infiltration. This module states a cell-integrated reference
update and proves the resulting whole-grid ledger. It does not prove that the
released second-order predictor-corrector solver uses these exact face values,
or that its ghost-cell boundary choices match the abstract boundary fluxes.
-/

namespace GeoLean.Dynamics.AI150Continuity

open GeoLean.Continuum.RectangularFiniteVolumeMass

structure WaterCell where
  depth : ℚ
  eastUnitDischarge : ℚ
  southUnitDischarge : ℚ
  northUnitDischarge : ℚ
  rainfallRate : ℚ
  infiltrationRate : ℚ

structure WaterRow where
  westUnitDischarge : ℚ
  cells : List WaterCell

/-- The explicitly stated uniform Cartesian computational domain. Each
cell has width `dx`, height `dy`, and nonzero positive area. -/
structure WaterGrid where
  nx : Nat
  ny : Nat
  positiveNx : 0 < nx
  positiveNy : 0 < ny
  dx : ℚ
  dy : ℚ
  positiveDx : 0 < dx
  positiveDy : 0 < dy
  sourceAnchor : String
  anchorSpecified : sourceAnchor ≠ ""
  rows : List WaterRow
  rowCount : rows.length = ny
  columnCount : ∀ row ∈ rows, row.cells.length = nx

def toCell (dx dy : ℚ) (cell : WaterCell) : Cell :=
  { before := cell.depth * dx * dy
    eastOut := cell.eastUnitDischarge * dy
    southIn := cell.southUnitDischarge * dx
    northOut := cell.northUnitDischarge * dx
    externalSource := (cell.rainfallRate - cell.infiltrationRate) * dx * dy }

def toRow (dx dy : ℚ) (row : WaterRow) : Row :=
  { westIn := row.westUnitDischarge * dy
    cells := row.cells.map (toCell dx dy) }

def toRows (grid : WaterGrid) : List Row :=
  grid.rows.map (toRow grid.dx grid.dy)

/-- Integrating AI150 Eq. (1) over each cell and applying the conservative
face-flux update leaves only boundary fluxes and rainfall minus infiltration
in the grid inventory. `netVerticalBoundary` must be justified by matching
all internal north/south faces and the selected external boundary treatment. -/
theorem water_volume_boundary_source_balance (grid : WaterGrid)
    (duration netVerticalBoundary : ℚ)
    (verticalFaceContract :
      southFlux (toRows grid) - northFlux (toRows grid) =
        netVerticalBoundary) :
    gridAfter duration (toRows grid) = gridBefore (toRows grid) + duration *
      (westBoundary (toRows grid) - eastBoundary (toRows grid) +
       netVerticalBoundary + externalSource (toRows grid)) := by
  exact boundary_source_balance duration netVerticalBoundary (toRows grid)
    verticalFaceContract

#print axioms water_volume_boundary_source_balance

end GeoLean.Dynamics.AI150Continuity
