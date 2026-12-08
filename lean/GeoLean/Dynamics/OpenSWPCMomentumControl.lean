import GeoLean.Continuum.LayeredFiniteVolumeMass

/-!
# OpenSWPC momentum control from printed Methods equation (1)

Maeda et al. (2017), OpenSWPC, physical PDF page 3, Eq. (1), prints
ρ ∂ₜvᵢ = Σⱼ ∂ⱼσᵢⱼ + fᵢ for a two- or three-dimensional viscoelastic body.
For one velocity component, a static density, cell volumes, and oriented
face-integrated stress transfers give the exact finite-volume momentum
ledger below. This is an independent conservation V&V control. It is not
the paper's staggered-grid FDM, viscoelastic memory law, or numerical error
analysis. A common face must have equal transfers on its two adjacent cells
before the global boundary-only theorem applies.

Each named face transfer is signed as minus the outward stress-traction
integral for the selected component. Thus the ledger's incoming-minus-
outgoing face convention represents the positive stress divergence in the
printed equation. Body force density times cell volume has force units;
duration times force has momentum units.
-/

namespace GeoLean.Dynamics.OpenSWPCMomentumControl

open GeoLean.Continuum.RectangularFiniteVolumeMass
open GeoLean.Continuum.LayeredFiniteVolumeMass

structure MomentumCell where
  density : ℚ
  velocity : ℚ
  volume : ℚ
  eastStressOut : ℚ
  southStressIn : ℚ
  northStressOut : ℚ
  bodyForceDensity : ℚ
  deriving DecidableEq, Repr

def toLedgerCell (cell : MomentumCell) : Cell :=
  { before := cell.density * cell.velocity * cell.volume
    eastOut := cell.eastStressOut
    southIn := cell.southStressIn
    northOut := cell.northStressOut
    externalSource := cell.bodyForceDensity * cell.volume }

structure MomentumRow where
  westStressIn : ℚ
  cells : List MomentumCell
  deriving DecidableEq, Repr

def toLedgerRow (row : MomentumRow) : Row :=
  { westIn := row.westStressIn, cells := row.cells.map toLedgerCell }

structure MomentumLayer where
  rows : List MomentumRow
  bottomStressIn : ℚ
  topStressOut : ℚ
  deriving DecidableEq, Repr

def toLedgerLayer (layer : MomentumLayer) : Layer :=
  { rows := layer.rows.map toLedgerRow
    bottomIn := layer.bottomStressIn
    topOut := layer.topStressOut }

def ledgerLayers (layers : List MomentumLayer) : List Layer :=
  layers.map toLedgerLayer

/-- The componentwise momentum resulting from all cell updates equals
initial componentwise momentum plus the six boundary-face stress transfers
and volume-integrated body forces. Internal east/west transfers cancel by
construction; y and z matching remain visible as explicit contracts. -/
theorem all_face_momentum_balance (duration : ℚ)
    (layers : List MomentumLayer) :
    totalAfter duration (ledgerLayers layers) =
      totalBefore (ledgerLayers layers) + duration *
        (westFaces (ledgerLayers layers) - eastFaces (ledgerLayers layers) +
         southFaces (ledgerLayers layers) - northFaces (ledgerLayers layers) +
         bottomFaces (ledgerLayers layers) - topFaces (ledgerLayers layers) +
         sources (ledgerLayers layers)) := by
  exact all_faces_balance duration (ledgerLayers layers)

/-- With the actual mesh's y and z interior-face matches supplied, only
external stress transfers and declared body forces change total momentum. -/
theorem boundary_body_force_momentum_balance
    (duration yBoundary zBoundary : ℚ) (layers : List MomentumLayer)
    (yFaceContract : southFaces (ledgerLayers layers) -
      northFaces (ledgerLayers layers) = yBoundary)
    (zFaceContract : bottomFaces (ledgerLayers layers) -
      topFaces (ledgerLayers layers) = zBoundary) :
    totalAfter duration (ledgerLayers layers) =
      totalBefore (ledgerLayers layers) + duration *
        (westFaces (ledgerLayers layers) - eastFaces (ledgerLayers layers) +
         yBoundary + zBoundary + sources (ledgerLayers layers)) := by
  exact boundary_source_balance duration yBoundary zBoundary
    (ledgerLayers layers) yFaceContract zFaceContract

#print axioms all_face_momentum_balance
#print axioms boundary_body_force_momentum_balance

end GeoLean.Dynamics.OpenSWPCMomentumControl
