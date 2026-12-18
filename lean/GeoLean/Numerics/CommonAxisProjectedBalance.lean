import GeoLean.Numerics.PlanarTurn
import GeoLean.Numerics.ProjectedBalance2D

/-!
# Projected balance on a common axis

A sum of collinear projectors can determine one state coordinate even
when the full Cartesian state is underdetermined. The load must have
zero perpendicular component. A chosen zero-perpendicular representative
does not constrain the perpendicular component of other solutions.
-/

namespace GeoLean.Numerics.CommonAxisProjectedBalance

open scoped BigOperators
open GeoLean.Numerics.PlanarTurn (Plane UnitAxis toLocal toGlobal global_projection_roundtrip)
open GeoLean.Numerics.ProjectedBalance2D (dot projected act_projected)

noncomputable section

variable {ι : Type*}

def scale (axis : Plane) (amount : ℝ) : Plane :=
  (amount * axis.1, amount * axis.2)

def perpendicular (axis v : Plane) : ℝ := (toLocal axis v).2

def effectiveWeight (s : Finset ι) (w factor : ι → ℝ) : ℝ :=
  ∑ i ∈ s, w i * factor i ^ 2

private theorem dot_scale_left (axis v : Plane) (amount : ℝ) :
    dot (scale axis amount) v = amount * dot axis v := by
  unfold scale dot
  dsimp only
  ring

private theorem dot_scale_unit (axis : Plane) (unit : UnitAxis axis) (amount : ℝ) :
    dot axis (scale axis amount) = amount := by
  change axis.1 ^ 2 + axis.2 ^ 2 = 1 at unit
  calc
    _ = amount * (axis.1 ^ 2 + axis.2 ^ 2) := by unfold dot scale; dsimp only; ring
    _ = _ := by rw [unit, mul_one]

theorem scaled_axis_has_zero_perpendicular (axis : Plane) (amount : ℝ) :
    perpendicular axis (scale axis amount) = 0 := by
  unfold perpendicular toLocal GeoLean.Numerics.OrientedTransverseBalance.project scale
  dsimp only
  ring

private theorem state_eq_of_coordinates {axis u v : Plane} (unit : UnitAxis axis)
    (parallelEq : dot axis u = dot axis v)
    (perpendicularEq : perpendicular axis u = perpendicular axis v) : u = v := by
  have localEq : toLocal axis u = toLocal axis v := by
    apply Prod.ext
    · exact parallelEq
    · exact perpendicularEq
  have globalEq := congrArg (toGlobal axis) localEq
  simpa only [global_projection_roundtrip axis u unit, global_projection_roundtrip axis v unit] using globalEq

private theorem sum_projected_coordinate (s : Finset ι) (w factor : ι → ℝ) (n : ι → Plane)
    (axis v : Plane) (coordinate : Plane → ℝ)
    (scaleCoordinate : ∀ (a : Plane) (q : ℝ), coordinate (scale a q) = q * coordinate a)
    (aligned : ∀ i ∈ s, w i = 0 ∨ n i = scale axis (factor i)) :
    (∑ i ∈ s, w i * dot (n i) v * coordinate (n i)) =
      (effectiveWeight s w factor * dot axis v) * coordinate axis := by
  calc
    _ = ∑ i ∈ s, (w i * factor i ^ 2) * (dot axis v * coordinate axis) := by
      apply Finset.sum_congr rfl
      intro i hi
      rcases aligned i hi with zero | same
      · simp [zero]
      · rw [same, dot_scale_left, scaleCoordinate]
        ring
    _ = (∑ i ∈ s, w i * factor i ^ 2) * (dot axis v * coordinate axis) :=
      (Finset.sum_mul _ _ _).symm
    _ = _ := by unfold effectiveWeight; ring

/-- A zero-weight direction imposes no alignment condition. Nonzero directions
may point along either orientation of the common axis. -/
theorem projected_action_on_common_axis (s : Finset ι) (w factor : ι → ℝ) (n : ι → Plane)
    (axis v : Plane) (aligned : ∀ i ∈ s, w i = 0 ∨ n i = scale axis (factor i)) :
    (projected s w n 0).act v = scale axis (effectiveWeight s w factor * dot axis v) := by
  rw [act_projected]
  apply Prod.ext
  · simpa only [zero_mul, zero_add, scale] using
      sum_projected_coordinate s w factor n axis v Prod.fst (fun _ _ => rfl) aligned
  · simpa only [zero_mul, zero_add, scale] using
      sum_projected_coordinate s w factor n axis v Prod.snd (fun _ _ => rfl) aligned

/-- When the active directions are unit vectors collinear with the unit
common axis, their signed scalar factors square to one. -/
theorem effective_weight_of_signed_unit_factors (s : Finset ι) (w factor : ι → ℝ)
    (unitFactors : ∀ i ∈ s, w i = 0 ∨ factor i ^ 2 = 1) :
    effectiveWeight s w factor = ∑ i ∈ s, w i := by
  unfold effectiveWeight
  apply Finset.sum_congr rfl
  intro i hi
  rcases unitFactors i hi with zero | one
  · simp [zero]
  · rw [one, mul_one]

/-- For unit directions on one unit axis, the sum acts as the
ordinary total weight times the orthogonal projection onto the axis. -/
theorem projected_unit_action_on_common_axis (s : Finset ι) (w factor : ι → ℝ) (n : ι → Plane)
    (axis v : Plane) (unit : UnitAxis axis)
    (directionsUnit : ∀ i ∈ s, w i = 0 ∨ UnitAxis (n i))
    (aligned : ∀ i ∈ s, w i = 0 ∨ n i = scale axis (factor i)) :
    (projected s w n 0).act v = scale axis ((∑ i ∈ s, w i) * dot axis v) := by
  rw [projected_action_on_common_axis s w factor n axis v aligned]
  rw [effective_weight_of_signed_unit_factors s w factor]
  intro i hi
  rcases directionsUnit i hi with zero | directionUnit
  · exact Or.inl zero
  rcases aligned i hi with zero | same
  · exact Or.inl zero
  right
  rw [same] at directionUnit
  change (factor i * axis.1) ^ 2 + (factor i * axis.2) ^ 2 = 1 at directionUnit
  change axis.1 ^ 2 + axis.2 ^ 2 = 1 at unit
  calc
    factor i ^ 2 = factor i ^ 2 * (axis.1 ^ 2 + axis.2 ^ 2) := by rw [unit, mul_one]
    _ = (factor i * axis.1) ^ 2 + (factor i * axis.2) ^ 2 := by ring
    _ = 1 := directionUnit

/-- The full equation determines only a unique parallel coordinate. Its
perpendicular condition is imposed on the load and leaves the state free. -/
theorem balance_iff_parallel_and_zero_perpendicular_load
    (s : Finset ι) (w factor : ι → ℝ) (n : ι → Plane) (axis v load : Plane)
    (unit : UnitAxis axis) (aligned : ∀ i ∈ s, w i = 0 ∨ n i = scale axis (factor i))
    (weightNonzero : effectiveWeight s w factor ≠ 0) :
    (projected s w n 0).act v = load ↔
      dot axis v = dot axis load / effectiveWeight s w factor ∧ perpendicular axis load = 0 := by
  rw [projected_action_on_common_axis s w factor n axis v aligned]
  constructor
  · intro balance
    have parallelEq : effectiveWeight s w factor * dot axis v = dot axis load := by
      simpa only [dot_scale_unit axis unit] using congrArg (dot axis) balance
    have perpendicularEq : (0 : ℝ) = perpendicular axis load := by
      simpa only [scaled_axis_has_zero_perpendicular] using congrArg (perpendicular axis) balance
    refine ⟨(eq_div_iff weightNonzero).2 ?_, perpendicularEq.symm⟩
    calc
      dot axis v * effectiveWeight s w factor = effectiveWeight s w factor * dot axis v := mul_comm _ _
      _ = _ := parallelEq
  · rintro ⟨parallelEq, perpendicularEq⟩
    apply state_eq_of_coordinates unit
    · rw [dot_scale_unit axis unit, parallelEq]
      calc
        _ = (dot axis load / effectiveWeight s w factor) * effectiveWeight s w factor := mul_comm _ _
        _ = _ := div_mul_cancel₀ _ weightNonzero
    · rw [scaled_axis_has_zero_perpendicular, perpendicularEq]

/-- Choose the solution with zero perpendicular coordinate without
inventing a perpendicular load. All other solutions agree on the parallel coordinate. -/
theorem canonical_solution_on_common_axis
    (s : Finset ι) (w factor : ι → ℝ) (n : ι → Plane) (axis load : Plane)
    (unit : UnitAxis axis) (aligned : ∀ i ∈ s, w i = 0 ∨ n i = scale axis (factor i))
    (weightNonzero : effectiveWeight s w factor ≠ 0) (compatible : perpendicular axis load = 0) :
    let v := scale axis (dot axis load / effectiveWeight s w factor)
    (projected s w n 0).act v = load ∧ perpendicular axis v = 0 := by
  dsimp only
  constructor
  · apply (balance_iff_parallel_and_zero_perpendicular_load s w factor n axis _ load unit aligned weightNonzero).2
    exact ⟨dot_scale_unit axis unit _, compatible⟩
  · exact scaled_axis_has_zero_perpendicular axis _

/-- The canonical representative is the only solution with zero
perpendicular state coordinate. -/
theorem canonical_solution_unique_with_zero_perpendicular
    (s : Finset ι) (w factor : ι → ℝ) (n : ι → Plane) (axis load : Plane)
    (unit : UnitAxis axis) (aligned : ∀ i ∈ s, w i = 0 ∨ n i = scale axis (factor i))
    (weightNonzero : effectiveWeight s w factor ≠ 0) (compatible : perpendicular axis load = 0) :
    ∃! v, (projected s w n 0).act v = load ∧ perpendicular axis v = 0 := by
  let candidate := scale axis (dot axis load / effectiveWeight s w factor)
  refine ⟨candidate, canonical_solution_on_common_axis s w factor n axis load unit aligned weightNonzero compatible, ?_⟩
  intro any solution
  have parallelEq :=
    ((balance_iff_parallel_and_zero_perpendicular_load s w factor n axis any load unit aligned weightNonzero).1
      solution.1).1
  apply state_eq_of_coordinates unit
  · calc
      _ = dot axis load / effectiveWeight s w factor := parallelEq
      _ = _ := (dot_scale_unit axis unit _).symm
  · rw [solution.2]
    exact (scaled_axis_has_zero_perpendicular axis _).symm

/-- Transport along each contributing output direction is invariant across
states with the same parallel component. A zero-rate output is immaterial. -/
theorem collinear_transport_terms_eq
    (s : Finset ι) (rate factor : ι → ℝ) (direction : ι → Plane) (axis u v : Plane)
    (collinear : ∀ i ∈ s, rate i = 0 ∨ direction i = scale axis (factor i))
    (parallelEq : dot axis u = dot axis v) :
    ∀ i ∈ s, rate i * dot (direction i) u = rate i * dot (direction i) v := by
  intro i hi
  rcases collinear i hi with zero | same
  · simp [zero]
  · rw [same, dot_scale_left, dot_scale_left, parallelEq]

theorem collinear_transport_sum_eq_of_common_balance
    (s outputs : Finset ι) (w factor rate outputFactor : ι → ℝ) (n direction : ι → Plane)
    (axis u v load : Plane) (unit : UnitAxis axis)
    (aligned : ∀ i ∈ s, w i = 0 ∨ n i = scale axis (factor i))
    (weightNonzero : effectiveWeight s w factor ≠ 0)
    (collinear : ∀ i ∈ outputs, rate i = 0 ∨ direction i = scale axis (outputFactor i))
    (solutionU : (projected s w n 0).act u = load) (solutionV : (projected s w n 0).act v = load) :
    (∑ i ∈ outputs, rate i * dot (direction i) u) = ∑ i ∈ outputs, rate i * dot (direction i) v := by
  have parallelU :=
    ((balance_iff_parallel_and_zero_perpendicular_load s w factor n axis u load unit aligned weightNonzero).1
      solutionU).1
  have parallelV :=
    ((balance_iff_parallel_and_zero_perpendicular_load s w factor n axis v load unit aligned weightNonzero).1
      solutionV).1
  exact Finset.sum_congr rfl
    (collinear_transport_terms_eq outputs rate outputFactor direction axis u v collinear
      (parallelU.trans parallelV.symm))

end

end GeoLean.Numerics.CommonAxisProjectedBalance
