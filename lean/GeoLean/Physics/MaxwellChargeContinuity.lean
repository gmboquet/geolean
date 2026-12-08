import Mathlib.Tactic.Ring

/-! A source-free-algebra Maxwell conservation foundation.

The face values represent electric displacement D and free current J on one
rectangular cell. Four corner values represent magnetic field intensity H.
The update is the face-integrated Ampère–Maxwell equation ∂t D + J = curl H.
Gauss's equation identifies charge with div D. The discrete div-curl identity
is proved from the four-corner stencil, not taken as an axiom. The theorem does
not choose a constitutive relation between D and E, a material, geometry,
initial field, boundary data, or observational accuracy.
-/

namespace GeoLean.Physics.MaxwellChargeContinuity

structure Faces where
  east : ℚ
  west : ℚ
  north : ℚ
  south : ℚ
  deriving DecidableEq, Repr

structure Corners where
  northeast : ℚ
  northwest : ℚ
  southeast : ℚ
  southwest : ℚ
  deriving DecidableEq, Repr

/-- Outward discrete divergence, with cell width and height absorbed into the
face-integrated quantities. -/
def divergence (field : Faces) : ℚ :=
  field.east - field.west + field.north - field.south

/-- The Ampère magnetic curl on the four cell faces. -/
def magneticCurl (field : Corners) : Faces :=
  { east := field.northeast - field.southeast
    west := field.northwest - field.southwest
    north := -(field.northeast - field.northwest)
    south := -(field.southeast - field.southwest) }

/-- A single exact integrated Ampère–Maxwell step, ∆D = ∆t(curl H − J). -/
def ampereStep (duration : ℚ) (displacement current : Faces)
    (magnetic : Corners) : Faces :=
  let curl := magneticCurl magnetic
  { east := displacement.east + duration * (curl.east - current.east)
    west := displacement.west + duration * (curl.west - current.west)
    north := displacement.north + duration * (curl.north - current.north)
    south := displacement.south + duration * (curl.south - current.south) }

/-- The topological div-curl cancellation on this cell is exact. -/
theorem divergence_magneticCurl_zero (magnetic : Corners) :
    divergence (magneticCurl magnetic) = 0 := by
  unfold divergence magneticCurl
  ring

/-- Gauss's law before and after the Ampère step gives local charge
continuity, with no extra physical or logical axiom. -/
theorem charge_continuity (duration : ℚ) (displacement current : Faces)
    (magnetic : Corners) :
    divergence (ampereStep duration displacement current magnetic) -
      divergence displacement + duration * divergence current = 0 := by
  unfold divergence ampereStep magneticCurl
  ring

/-- An explicit Gauss-law interface for source records that name charge. -/
theorem charge_continuity_of_gauss
    (duration chargeBefore chargeAfter : ℚ)
    (displacement current : Faces) (magnetic : Corners)
    (gaussBefore : divergence displacement = chargeBefore)
    (gaussAfter : divergence (ampereStep duration displacement current magnetic) =
      chargeAfter) :
    chargeAfter - chargeBefore + duration * divergence current = 0 := by
  rw [← gaussBefore, ← gaussAfter]
  exact charge_continuity duration displacement current magnetic

#print axioms divergence_magneticCurl_zero
#print axioms charge_continuity
#print axioms charge_continuity_of_gauss

end GeoLean.Physics.MaxwellChargeContinuity
