import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

/-! A model interface that keeps the ordinary scientific inputs visible.

The finite domain, material composition, initial state, boundary fluxes, and
internal coupling are separate fields. The boundary/geometry provenance label
records whether a paper states the domain or an interpreter infers it; this
label is source evidence, not a mathematical proof of the inferred geometry.
The conservation theorem is parametric in material and flux/coupling laws.
-/

namespace GeoLean.Continuum.CoupledModelBalance

inductive DomainOrigin where
  | stated
  | inferred
  deriving DecidableEq, Repr

structure DomainDeclaration where
  origin : DomainOrigin
  spatialExtent : String
  geometry : String
  sourceAnchor : String
  interpretation : String
  extentSpecified : spatialExtent ≠ ""
  geometrySpecified : geometry ≠ ""
  anchorSpecified : sourceAnchor ≠ ""
  interpretationSpecified : interpretation ≠ ""

structure Cell (Material : Type) where
  material : Material
  initialFirst : ℚ
  initialSecond : ℚ
  sourceFirst : ℚ
  sourceSecond : ℚ

/-- Material-dependent closures and a conservative internal exchange law. -/
structure Laws (Material : Type) where
  fluxFirst : Material → ℚ → ℚ → ℚ
  fluxSecond : Material → ℚ → ℚ → ℚ
  exchange : Material → ℚ → ℚ → ℚ

structure Boundary where
  incomingFirst : ℚ
  incomingSecond : ℚ

structure Model (Material : Type) where
  domainDeclaration : DomainDeclaration
  cells : List (Cell Material)
  compositionOrigin : DomainOrigin
  compositionSourceAnchor : String
  compositionInterpretation : String
  compositionAnchorSpecified : compositionSourceAnchor ≠ ""
  compositionInterpretationSpecified : compositionInterpretation ≠ ""
  homogeneousMaterial : Option Material
  homogeneousCorrect : ∀ material, homogeneousMaterial = some material →
    ∀ cell ∈ cells, cell.material = material
  laws : Laws Material
  boundary : Boundary
  duration : ℚ

def outFirst (laws : Laws Material) (cell : Cell Material) : ℚ :=
  laws.fluxFirst cell.material cell.initialFirst cell.initialSecond
def outSecond (laws : Laws Material) (cell : Cell Material) : ℚ :=
  laws.fluxSecond cell.material cell.initialFirst cell.initialSecond
def internalExchange (laws : Laws Material) (cell : Cell Material) : ℚ :=
  laws.exchange cell.material cell.initialFirst cell.initialSecond

/-- Apply two local balance equations; internal exchange enters with opposite
signs in the two phenomena. -/
def evolve (laws : Laws Material) (duration incomingFirst incomingSecond : ℚ) :
    List (Cell Material) → List (ℚ × ℚ)
  | [] => []
  | cell :: rest =>
      (cell.initialFirst + duration *
         (incomingFirst - outFirst laws cell + cell.sourceFirst +
          internalExchange laws cell),
       cell.initialSecond + duration *
         (incomingSecond - outSecond laws cell + cell.sourceSecond -
          internalExchange laws cell)) ::
      evolve laws duration (outFirst laws cell) (outSecond laws cell) rest

def lastOut (laws : Laws Material) (incomingFirst incomingSecond : ℚ) :
    List (Cell Material) → ℚ × ℚ
  | [] => (incomingFirst, incomingSecond)
  | cell :: rest => lastOut laws (outFirst laws cell) (outSecond laws cell) rest

def initialTotal (cells : List (Cell Material)) : ℚ :=
  (cells.map fun cell => cell.initialFirst + cell.initialSecond).sum
def sourceTotal (cells : List (Cell Material)) : ℚ :=
  (cells.map fun cell => cell.sourceFirst + cell.sourceSecond).sum
def evolvedTotal (rows : List (ℚ × ℚ)) : ℚ :=
  (rows.map fun row => row.1 + row.2).sum

/-- Total inventory changes only through the declared external sources and
net boundary flux. The internal coupling cancels for every material law. -/
theorem coupled_total_balance (laws : Laws Material)
    (duration incomingFirst incomingSecond : ℚ) (cells : List (Cell Material)) :
    evolvedTotal (evolve laws duration incomingFirst incomingSecond cells) =
      initialTotal cells + duration *
        (incomingFirst + incomingSecond - (lastOut laws incomingFirst incomingSecond cells).1 -
         (lastOut laws incomingFirst incomingSecond cells).2 + sourceTotal cells) := by
  induction cells generalizing incomingFirst incomingSecond with
  | nil =>
      simp [evolve, evolvedTotal, initialTotal, sourceTotal, lastOut]
  | cons cell rest ih =>
      simp only [evolve, lastOut, evolvedTotal, initialTotal, sourceTotal,
        List.map_cons, List.sum_cons]
      have h := ih (outFirst laws cell) (outSecond laws cell)
      unfold evolvedTotal initialTotal sourceTotal at h
      rw [h]
      ring

def run (model : Model Material) : List (ℚ × ℚ) :=
  evolve model.laws model.duration model.boundary.incomingFirst
    model.boundary.incomingSecond model.cells

theorem model_total_balance (model : Model Material) :
    evolvedTotal (run model) = initialTotal model.cells + model.duration *
      (model.boundary.incomingFirst + model.boundary.incomingSecond -
       (lastOut model.laws model.boundary.incomingFirst
         model.boundary.incomingSecond model.cells).1 -
       (lastOut model.laws model.boundary.incomingFirst
         model.boundary.incomingSecond model.cells).2 + sourceTotal model.cells) := by
  simpa only [run] using coupled_total_balance model.laws model.duration
    model.boundary.incomingFirst model.boundary.incomingSecond model.cells

#print axioms coupled_total_balance
#print axioms model_total_balance

end GeoLean.Continuum.CoupledModelBalance
