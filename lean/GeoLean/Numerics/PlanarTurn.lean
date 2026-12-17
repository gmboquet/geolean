import GeoLean.Numerics.CartesianJunctionBalance

/-!
# Planar frame transfer and axial resultant differences

Axial and transverse coordinates use a fixed unit tangent and its left
normal. The two sides of an internal connection can use different such
frames if they represent the same global impulse on the same support.
-/

namespace GeoLean.Numerics.PlanarTurn

open GeoLean.Numerics.OrientedTransverseBalance (project)
open GeoLean.Numerics.CartesianJunctionBalance (armImpulse arm_impulse_projects)
open scoped BigOperators

abbrev Plane := ℝ × ℝ
abbrev UnitAxis (axis : Plane) : Prop := axis.1 ^ 2 + axis.2 ^ 2 = 1

/-- Record one global vector in a unit tangent and its leftward normal. -/
noncomputable def toLocal (axis globalVector : Plane) : Plane :=
  (project axis.1 axis.2 globalVector.1 globalVector.2,
    project (-axis.2) axis.1 globalVector.1 globalVector.2)

/-- Reconstruct a vector from its axial and transverse components. -/
noncomputable def toGlobal (axis localVector : Plane) : Plane :=
  armImpulse axis.1 axis.2 1 localVector.1 localVector.2

theorem local_projection_roundtrip (axis localVector : Plane) (unit : UnitAxis axis) :
    toLocal axis (toGlobal axis localVector) = localVector := by
  have coordinates := arm_impulse_projects axis.1 axis.2 1 localVector.1 localVector.2 unit
  dsimp only at coordinates
  apply Prod.ext
  · simpa only [toLocal, toGlobal, one_mul] using coordinates.1
  · simpa only [toLocal, toGlobal, one_mul] using coordinates.2

theorem global_projection_roundtrip (axis globalVector : Plane) (unit : UnitAxis axis) :
    toGlobal axis (toLocal axis globalVector) = globalVector := by
  change axis.1 ^ 2 + axis.2 ^ 2 = 1 at unit
  apply Prod.ext
  · calc
      _ = globalVector.1 * (axis.1 ^ 2 + axis.2 ^ 2) := by
        unfold toGlobal toLocal armImpulse project
        dsimp only
        ring
      _ = _ := by rw [unit, mul_one]
  · calc
      _ = globalVector.2 * (axis.1 ^ 2 + axis.2 ^ 2) := by
        unfold toGlobal toLocal armImpulse project
        dsimp only
        ring
      _ = _ := by rw [unit, mul_one]

/-- A single globally oriented transfer enters its destination and leaves
its origin. The local representations can use different frame axes. -/
theorem two_frame_transfer_cancel (originAxis destinationAxis globalImpulse : Plane)
    (originUnit : UnitAxis originAxis) (destinationUnit : UnitAxis destinationAxis) :
    toGlobal destinationAxis (toLocal destinationAxis globalImpulse) -
      toGlobal originAxis (toLocal originAxis globalImpulse) = 0 := by
  rw [global_projection_roundtrip destinationAxis globalImpulse destinationUnit,
    global_projection_roundtrip originAxis globalImpulse originUnit, sub_self]

/-- Summing over a finite roster cancels every internal connection,
including self-loops and parallel connections. Both endpoints must
belong to the admitted node roster. -/
theorem finite_connection_incidence_cancel {Node Edge : Type*} [DecidableEq Node]
    (nodes : Finset Node) (edges : Finset Edge)
    (origin destination : Edge → Node) (axis : Node → Plane) (transfer : Edge → Plane)
    (originIncluded : ∀ edge ∈ edges, origin edge ∈ nodes)
    (destinationIncluded : ∀ edge ∈ edges, destination edge ∈ nodes)
    (unit : ∀ node ∈ nodes, UnitAxis (axis node)) :
    (∑ node ∈ nodes, ∑ edge ∈ edges,
      ((if node = destination edge then toGlobal (axis node) (toLocal (axis node) (transfer edge)) else 0) -
        (if node = origin edge then toGlobal (axis node) (toLocal (axis node) (transfer edge)) else 0))) =
      0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro edge member
  simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq', destinationIncluded edge member,
    originIncluded edge member, if_true]
  exact two_frame_transfer_cancel (axis (origin edge)) (axis (destination edge)) (transfer edge)
    (unit _ (originIncluded edge member)) (unit _ (destinationIncluded edge member))

/-- The mean signed amplitude times the change of direction. -/
noncomputable def directionPart (incoming outgoing : Plane) (incomingAxial outgoingAxial : ℝ) : Plane :=
  ((incomingAxial + outgoingAxial) / 2) • (incoming - outgoing)

/-- The change of signed amplitude times the mean direction. -/
noncomputable def amplitudePart (incoming outgoing : Plane) (incomingAxial outgoingAxial : ℝ) : Plane :=
  (incomingAxial - outgoingAxial) • ((1 / 2 : ℝ) • (incoming + outgoing))

theorem mean_change_decomposition (incoming outgoing : Plane) (incomingAxial outgoingAxial : ℝ) :
    directionPart incoming outgoing incomingAxial outgoingAxial +
      amplitudePart incoming outgoing incomingAxial outgoingAxial =
      incomingAxial • incoming - outgoingAxial • outgoing := by
  apply Prod.ext <;>
    simp only [directionPart, amplitudePart, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

noncomputable def dot (a b : Plane) : ℝ := project a.1 a.2 b.1 b.2

private theorem dot_scaled (a b : Plane) (s t : ℝ) :
    dot (s • a) (t • b) = s * t * dot a b := by
  simp only [dot, project, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- Unit axes make their difference orthogonal to their mean, even
when the directions coincide or are exactly opposite. -/
theorem axis_change_orthogonal_to_mean (incoming outgoing : Plane)
    (incomingUnit : UnitAxis incoming) (outgoingUnit : UnitAxis outgoing) :
    dot (incoming - outgoing) ((1 / 2 : ℝ) • (incoming + outgoing)) = 0 := by
  change incoming.1 ^ 2 + incoming.2 ^ 2 = 1 at incomingUnit
  change outgoing.1 ^ 2 + outgoing.2 ^ 2 = 1 at outgoingUnit
  calc
    _ = ((incoming.1 ^ 2 + incoming.2 ^ 2) - (outgoing.1 ^ 2 + outgoing.2 ^ 2)) / 2 := by
      simp only [dot, project, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    _ = _ := by rw [incomingUnit, outgoingUnit]; norm_num

theorem split_parts_orthogonal (incoming outgoing : Plane) (incomingAxial outgoingAxial : ℝ)
    (incomingUnit : UnitAxis incoming) (outgoingUnit : UnitAxis outgoing) :
    dot (directionPart incoming outgoing incomingAxial outgoingAxial)
      (amplitudePart incoming outgoing incomingAxial outgoingAxial) = 0 := by
  unfold directionPart amplitudePart
  rw [dot_scaled, axis_change_orthogonal_to_mean incoming outgoing incomingUnit outgoingUnit, mul_zero]

end GeoLean.Numerics.PlanarTurn
