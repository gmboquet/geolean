import GeoLean.Numerics.PlanarTurn
import GeoLean.Numerics.ProjectedBalance2D

/-!
# Stationary cross-section and cell frames

A face flux expressed in its own section frame is one Cartesian transfer.
Neighboring cells may represent it in different fixed orthonormal frames.
For a differentiable spatial frame the corresponding product rule contributes
a signed rotation term. These identities assume the actual face flux and
geometry have been specified independently.
-/

namespace GeoLean.Numerics.CrossSectionFrameTransfer

open scoped BigOperators Topology
open Filter
open GeoLean.Numerics.PlanarTurn
  (Plane UnitAxis toLocal toGlobal local_projection_roundtrip global_projection_roundtrip
    finite_connection_incidence_cancel dot)
open GeoLean.Numerics.ProjectedBalance2D (cross)
open GeoLean.Numerics.CartesianJunctionBalance (armImpulse)
open GeoLean.Numerics.OrientedTransverseBalance (project)

noncomputable section

/-- Express the same vector from a source section in the destination frame. -/
def reframe (source destination components : Plane) : Plane :=
  toLocal destination (toGlobal source components)

theorem reframe_dot_cross (source destination components : Plane) :
    reframe source destination components =
      (dot destination source * components.1 - cross destination source * components.2,
       cross destination source * components.1 + dot destination source * components.2) := by
  apply Prod.ext <;>
    unfold reframe toLocal toGlobal dot cross armImpulse project <;>
    dsimp only <;> ring

theorem reframe_projects_to_global (source destination components : Plane)
    (unit : UnitAxis destination) :
    toGlobal destination (reframe source destination components) = toGlobal source components :=
  global_projection_roundtrip destination (toGlobal source components) unit

theorem reframe_roundtrip (source destination components : Plane)
    (sourceUnit : UnitAxis source) (destinationUnit : UnitAxis destination) :
    reframe destination source (reframe source destination components) = components := by
  unfold reframe
  rw [global_projection_roundtrip destination (toGlobal source components) destinationUnit,
    local_projection_roundtrip source components sourceUnit]

private theorem global_add (axis a b : Plane) :
    toGlobal axis (a + b) = toGlobal axis a + toGlobal axis b := by
  apply Prod.ext <;> simp only [toGlobal, armImpulse, Prod.fst_add, Prod.snd_add] <;> ring

private theorem global_sub (axis a b : Plane) :
    toGlobal axis (a - b) = toGlobal axis a - toGlobal axis b := by
  apply Prod.ext <;> simp only [toGlobal, armImpulse, Prod.fst_sub, Prod.snd_sub] <;> ring

private theorem global_neg (axis a : Plane) :
    toGlobal axis (-a) = -toGlobal axis a := by
  apply Prod.ext <;> simp only [toGlobal, armImpulse, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- The vectors are extensive impulses in the units of the cell inventory.
The external load is supplied in Cartesian coordinates. -/
def localCellUpdate (cell upstream downstream opening inflow outflow load : Plane) : Plane :=
  opening + reframe upstream cell inflow - reframe downstream cell outflow + toLocal cell load

theorem local_cell_update_projects_to_global
    (cell upstream downstream opening inflow outflow load : Plane) (unit : UnitAxis cell) :
    toGlobal cell (localCellUpdate cell upstream downstream opening inflow outflow load) =
      toGlobal cell opening + toGlobal upstream inflow - toGlobal downstream outflow + load := by
  simp only [localCellUpdate, global_add, global_sub,
    reframe_projects_to_global upstream cell inflow unit,
    reframe_projects_to_global downstream cell outflow unit,
    global_projection_roundtrip cell load unit]

/-- The section need not align with either neighboring cell. Its single signed
transfer has opposite Cartesian contributions to the two cell inventories. -/
theorem shared_face_cancels (faceAxis upstream downstream impulse : Plane)
    (upstreamUnit : UnitAxis upstream) (downstreamUnit : UnitAxis downstream) :
    toGlobal upstream (-reframe faceAxis upstream impulse) +
      toGlobal downstream (reframe faceAxis downstream impulse) = 0 := by
  rw [global_neg, reframe_projects_to_global faceAxis upstream impulse upstreamUnit,
    reframe_projects_to_global faceAxis downstream impulse downstreamUnit, neg_add_cancel]

theorem finite_shared_face_incidence_cancel {Cell Face : Type*} [DecidableEq Cell]
    (cells : Finset Cell) (faces : Finset Face)
    (upstream downstream : Face → Cell) (cellAxis : Cell → Plane) (faceAxis flux : Face → Plane)
    (upstreamIncluded : ∀ face ∈ faces, upstream face ∈ cells)
    (downstreamIncluded : ∀ face ∈ faces, downstream face ∈ cells)
    (unit : ∀ cell ∈ cells, UnitAxis (cellAxis cell)) :
    (∑ cell ∈ cells, ∑ face ∈ faces,
      ((if cell = downstream face then toGlobal (cellAxis cell) (reframe (faceAxis face) (cellAxis cell) (flux face)) else 0) -
        (if cell = upstream face then toGlobal (cellAxis cell) (reframe (faceAxis face) (cellAxis cell) (flux face)) else 0))) =
      0 := by
  simpa only [reframe] using
    finite_connection_incidence_cancel cells faces upstream downstream cellAxis
      (fun face => toGlobal (faceAxis face) (flux face)) upstreamIncluded downstreamIncluded unit

/-- For a locally unit tangent the signed rotation rate is its two-dimensional
cross product with its spatial derivative. The frame is stationary in time. -/
theorem locally_unit_tangent_derivatives {tx ty : ℝ → ℝ} {x dx dy : ℝ}
    (txDerivative : HasDerivAt tx dx x) (tyDerivative : HasDerivAt ty dy x)
    (unit : UnitAxis (tx x, ty x)) (locallyUnit : ∀ᶠ y in 𝓝 x, UnitAxis (tx y, ty y)) :
    let κ := cross (tx x, ty x) (dx, dy)
    HasDerivAt tx (-κ * ty x) x ∧ HasDerivAt ty (κ * tx x) x := by
  have unitLaw : (fun y => tx y * tx y + ty y * ty y) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
    filter_upwards [locallyUnit] with y len
    change tx y ^ 2 + ty y ^ 2 = 1 at len
    simpa only [pow_two] using len
  have normDerivative :=
    ((txDerivative.fun_mul txDerivative).fun_add
      (tyDerivative.fun_mul tyDerivative)).congr_of_eventuallyEq unitLaw.symm
  have normRate := normDerivative.unique (hasDerivAt_const x (1 : ℝ))
  have orthogonal : tx x * dx + ty x * dy = 0 := by nlinarith only [normRate]
  have coordinates : toLocal (tx x, ty x) (dx, dy) = (0, cross (tx x, ty x) (dx, dy)) := by
    apply Prod.ext
    · exact orthogonal
    · unfold toLocal project cross
      dsimp only
      ring
  have original := global_projection_roundtrip (tx x, ty x) (dx, dy) unit
  rw [coordinates] at original
  have east : -cross (tx x, ty x) (dx, dy) * ty x = dx := by
    calc
      _ = (toGlobal (tx x, ty x) (0, cross (tx x, ty x) (dx, dy))).1 := by
        unfold toGlobal armImpulse
        dsimp only
        ring
      _ = _ := congrArg Prod.fst original
  have north : cross (tx x, ty x) (dx, dy) * tx x = dy := by
    calc
      _ = (toGlobal (tx x, ty x) (0, cross (tx x, ty x) (dx, dy))).2 := by
        unfold toGlobal armImpulse
        dsimp only
        ring
      _ = _ := congrArg Prod.snd original
  dsimp only
  rw [east, north]
  exact ⟨txDerivative, tyDerivative⟩

/-- With a leftward normal, the local derivative coordinates of a rotating
section flux are the along derivative minus curvature times the transverse
flux, and the transverse derivative plus curvature times the along flux. -/
theorem rotating_flux_derivatives {tx ty along across : ℝ → ℝ} {x κ aPrime bPrime : ℝ}
    (txDerivative : HasDerivAt tx (-κ * ty x) x) (tyDerivative : HasDerivAt ty (κ * tx x) x)
    (alongDerivative : HasDerivAt along aPrime x) (acrossDerivative : HasDerivAt across bPrime x) :
    let derivative := toGlobal (tx x, ty x) (aPrime - κ * across x, bPrime + κ * along x)
    HasDerivAt (fun z => (toGlobal (tx z, ty z) (along z, across z)).1) derivative.1 x ∧
      HasDerivAt (fun z => (toGlobal (tx z, ty z) (along z, across z)).2) derivative.2 x := by
  have eastFunction : (fun z => (toGlobal (tx z, ty z) (along z, across z)).1) =
      fun z => tx z * along z - ty z * across z := by
    funext z
    unfold toGlobal armImpulse
    dsimp only
    ring
  have northFunction : (fun z => (toGlobal (tx z, ty z) (along z, across z)).2) =
      fun z => ty z * along z + tx z * across z := by
    funext z
    unfold toGlobal armImpulse
    dsimp only
    ring
  dsimp only
  rw [eastFunction, northFunction]
  constructor
  · convert ((txDerivative.fun_mul alongDerivative).sub (tyDerivative.fun_mul acrossDerivative)) using 1 <;>
      simp only [toGlobal, armImpulse, one_mul] <;> ring
  · convert ((tyDerivative.fun_mul alongDerivative).add (txDerivative.fun_mul acrossDerivative)) using 1 <;>
      simp only [toGlobal, armImpulse, one_mul] <;> ring

end

end GeoLean.Numerics.CrossSectionFrameTransfer
