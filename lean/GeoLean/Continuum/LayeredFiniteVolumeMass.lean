import GeoLean.Continuum.RectangularFiniteVolumeMass
import Mathlib.Tactic.Ring

/-!
# Three-dimensional, layer-integrated finite-volume inventory

The x-face cancellation within each row comes from
`RectangularFiniteVolumeMass`. Each layer exposes summed y, lower-z, and
upper-z transfers. Identifying transfers at adjacent faces is an explicit
mesh contract; no continuum constitutive model or boundary condition is
silently inferred here. Every transfer has inventory-per-time units.
-/

namespace GeoLean.Continuum.LayeredFiniteVolumeMass

open GeoLean.Continuum.RectangularFiniteVolumeMass

structure Layer where
  rows : List Row
  bottomIn : ℚ
  topOut : ℚ
  deriving DecidableEq, Repr

def layerAfter (duration : ℚ) (layer : Layer) : ℚ :=
  gridAfter duration layer.rows + duration * (layer.bottomIn - layer.topOut)

def totalAfter (duration : ℚ) (layers : List Layer) : ℚ :=
  (layers.map (layerAfter duration)).sum
def totalBefore (layers : List Layer) : ℚ :=
  (layers.map fun layer => gridBefore layer.rows).sum
def westFaces (layers : List Layer) : ℚ :=
  (layers.map fun layer => westBoundary layer.rows).sum
def eastFaces (layers : List Layer) : ℚ :=
  (layers.map fun layer => eastBoundary layer.rows).sum
def southFaces (layers : List Layer) : ℚ :=
  (layers.map fun layer => southFlux layer.rows).sum
def northFaces (layers : List Layer) : ℚ :=
  (layers.map fun layer => northFlux layer.rows).sum
def bottomFaces (layers : List Layer) : ℚ :=
  (layers.map Layer.bottomIn).sum
def topFaces (layers : List Layer) : ℚ :=
  (layers.map Layer.topOut).sum
def sources (layers : List Layer) : ℚ :=
  (layers.map fun layer => externalSource layer.rows).sum

/-- A three-dimensional balance whose y and z internal faces remain visible
until their adjacency is established by the actual mesh and boundary data. -/
theorem all_faces_balance (duration : ℚ) (layers : List Layer) :
    totalAfter duration layers = totalBefore layers + duration *
      (westFaces layers - eastFaces layers + southFaces layers - northFaces layers +
       bottomFaces layers - topFaces layers + sources layers) := by
  induction layers with
  | nil =>
      simp [totalAfter, totalBefore, westFaces, eastFaces, southFaces,
        northFaces, bottomFaces, topFaces, sources]
  | cons layer rest ih =>
      simp only [totalAfter, totalBefore, westFaces, eastFaces, southFaces,
        northFaces, bottomFaces, topFaces, sources, List.map_cons, List.sum_cons,
        layerAfter] at ih ⊢
      rw [grid_balance, ih]
      ring

/-- The boundary/source ledger requires explicit cancellation contracts for
the y and z faces of the physical mesh. -/
theorem boundary_source_balance (duration yBoundary zBoundary : ℚ)
    (layers : List Layer)
    (yFaceContract : southFaces layers - northFaces layers = yBoundary)
    (zFaceContract : bottomFaces layers - topFaces layers = zBoundary) :
    totalAfter duration layers = totalBefore layers + duration *
      (westFaces layers - eastFaces layers + yBoundary + zBoundary + sources layers) := by
  rw [all_faces_balance]
  rw [← yFaceContract, ← zFaceContract]
  ring

#print axioms all_faces_balance
#print axioms boundary_source_balance

end GeoLean.Continuum.LayeredFiniteVolumeMass
