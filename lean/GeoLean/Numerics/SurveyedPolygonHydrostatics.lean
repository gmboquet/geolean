import GeoLean.Numerics.PlanarTurn
import GeoLean.Numerics.WetBedProjection
import Mathlib.Tactic

/-!
# Resting pressure on a fixed surveyed polygon

Consecutive surveyed vertices determine outward normal measures by a
fixed clockwise rotation of oriented edge displacements. For a physical
control volume the orientation and simple surveyed boundary have to be
admitted separately. Section apertures and wall sides must partition the
same signed boundary. No wall force is added on a section aperture.

The hydrostatic correction below acts on each adjacent cell's own pressure,
with one common reconstructed face measure. It includes beds at or above
the stationary free surface. These identities give a discrete rest balance;
they do not identify stresses in moving flow or a continuum limit.
-/

namespace GeoLean.Numerics.SurveyedPolygonHydrostatics

open scoped BigOperators

open PlanarTurn (Plane)
open WetBedProjection (pressure)

/-- Clockwise rotation of the directed edge. For an admitted
counterclockwise polygon this is edge length times its outward normal. -/
noncomputable def outwardMeasure (vertex : ℕ → Plane) (edge : ℕ) : Plane :=
  ((vertex (edge + 1)).2 - (vertex edge).2, -((vertex (edge + 1)).1 - (vertex edge).1))

/-- The oriented normal measures of the entire closed edge sequence
sum to zero. The argument keeps unequal lengths and turns. -/
theorem closed_polygon_normal_measure (vertex : ℕ → Plane) (sides : ℕ)
    (closed : vertex sides = vertex 0) :
    (∑ edge ∈ Finset.range sides, outwardMeasure vertex edge) = 0 := by
  apply Prod.ext
  · simp only [Prod.fst_sum, outwardMeasure]
    change (∑ edge ∈ Finset.range sides, ((vertex (edge + 1)).2 - (vertex edge).2)) = 0
    rw [Finset.sum_range_sub (fun i => (vertex i).2) sides, closed, sub_self]
  · simp only [Prod.snd_sum, outwardMeasure]
    change (∑ edge ∈ Finset.range sides, -((vertex (edge + 1)).1 - (vertex edge).1)) = 0
    rw [Finset.sum_neg_distrib, Finset.sum_range_sub (fun i => (vertex i).1) sides, closed, sub_self, neg_zero]

/-- A disjoint section and wall roster cannot create a pressure
resultant when both use the same hydrostatic pressure on a closed cell. -/
theorem section_wall_pressure_balance {Edge : Type*} [DecidableEq Edge]
    (all sections walls : Finset Edge) (measure : Edge → Plane) (pressure : ℝ)
    (separate : Disjoint sections walls) (complete : sections ∪ walls = all)
    (closed : (∑ edge ∈ all, measure edge) = 0) :
    (∑ edge ∈ sections, pressure • measure edge) +
      (∑ edge ∈ walls, pressure • measure edge) = 0 := by
  rw [← Finset.sum_union separate, complete, ← Finset.smul_sum, closed, smul_zero]

/-- At a stationary free surface, a bed above the surface has exactly
zero depth. -/
noncomputable def restDepth (stage bed : ℝ) : ℝ := max 0 (stage - bed)

/-- Hydrostatic lifting of a native cell depth to the shared crest. -/
noncomputable def reconstructedDepth (depth bed crest : ℝ) : ℝ :=
  max 0 (depth + bed - crest)

/-- The lifted depth depends only on the common stage and crest, even
when the original side is dry and its bed already lies above stage. -/
theorem reconstructed_depth_at_common_surface {stage bed crest : ℝ}
    (crestAbove : bed ≤ crest) :
    reconstructedDepth (restDepth stage bed) bed crest = restDepth stage crest := by
  unfold reconstructedDepth restDepth
  by_cases wet : bed ≤ stage
  · rw [max_eq_right (sub_nonneg.mpr wet)]
    congr 1
    ring
  · have dry : stage ≤ bed := (lt_of_not_ge wet).le
    rw [max_eq_left (sub_nonpos.mpr dry), zero_add,
      max_eq_left (sub_nonpos.mpr crestAbove), max_eq_left (sub_nonpos.mpr (dry.trans crestAbove))]

/-- The native central pressure and both signed hydrostatic side
corrections at zero velocity. -/
noncomputable def restFacePressures (gravity stage leftBed rightBed : ℝ) : ℝ × ℝ :=
  let crest := max leftBed rightBed
  let left := restDepth stage leftBed
  let right := restDepth stage rightBed
  let leftFace := pressure gravity (reconstructedDepth left leftBed crest)
  let rightFace := pressure gravity (reconstructedDepth right rightBed crest)
  let central := (leftFace + rightFace) / 2
  (central + (pressure gravity left - leftFace),
    central + (pressure gravity right - rightFace))

/-- The reconstructed face mass flux vanishes. Each corrected pressure
returns the pressure of its own cell. Both the fully wet and clipped
wet/dry cases use these same identities. -/
theorem hydrostatic_face_at_rest (gravity stage leftBed rightBed speed : ℝ) :
    let crest := max leftBed rightBed
    let left := reconstructedDepth (restDepth stage leftBed) leftBed crest
    let right := reconstructedDepth (restDepth stage rightBed) rightBed crest
    speed * (left - right) / 2 = 0 ∧
      restFacePressures gravity stage leftBed rightBed =
        (pressure gravity (restDepth stage leftBed),
         pressure gravity (restDepth stage rightBed)) := by
  have left := reconstructed_depth_at_common_surface (stage := stage) (le_max_left leftBed rightBed)
  have right := reconstructed_depth_at_common_surface (stage := stage) (le_max_right leftBed rightBed)
  dsimp only [restFacePressures]
  rw [left, right]
  constructor
  · ring
  · apply Prod.ext <;> dsimp only <;> ring

/-- At rest every shared section has its corrected cell pressure,
and every reflecting wall uses the same cell pressure, so the numerical
momentum flux has zero resultant on the full surveyed polygon. -/
theorem resting_polygon_pressure_balance (vertex : ℕ → Plane) (sides : ℕ)
    (closed : vertex sides = vertex 0) (sections walls : Finset ℕ)
    (separate : Disjoint sections walls) (complete : sections ∪ walls = Finset.range sides)
    (gravity stage bed : ℝ) (neighbourBed : ℕ → ℝ) :
    (∑ edge ∈ sections, (restFacePressures gravity stage bed (neighbourBed edge)).1 • outwardMeasure vertex edge) +
      (∑ edge ∈ walls, pressure gravity (restDepth stage bed) • outwardMeasure vertex edge) = 0 := by
  have corrected : ∀ edge ∈ sections,
      (restFacePressures gravity stage bed (neighbourBed edge)).1 • outwardMeasure vertex edge =
        pressure gravity (restDepth stage bed) • outwardMeasure vertex edge := by
    intro edge _
    have identity := (hydrostatic_face_at_rest gravity stage bed (neighbourBed edge) 0).2
    rw [identity]
  rw [Finset.sum_congr rfl corrected]
  exact section_wall_pressure_balance (Finset.range sides) sections walls (outwardMeasure vertex)
    (pressure gravity (restDepth stage bed)) separate complete
    (closed_polygon_normal_measure vertex sides closed)

/-- Sum the impulses on the two cells adjacent to one shared oriented
face. The common transported or reconstructed load cancels. Keep the
possibly different own-side pressures with their correct signs. -/
theorem paired_hydrostatic_side_correction (measure : Plane)
    (central commonPressure pressureMinus pressurePlus : ℝ) :
    -((central + (pressureMinus - commonPressure)) • measure) +
      (central + (pressurePlus - commonPressure)) • measure =
        (pressurePlus - pressureMinus) • measure := by
  apply Prod.ext <;>
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

/-- At fixed face measure the signed paired pressure differences
telescope along a cell sequence. For a variable surveyed measure the
per-face identity still holds; the full rest cancellation uses the
section and wall measures of each cell. -/
theorem telescope_paired_pressure_at_fixed_measure (steps : ℕ)
    (pressure central commonPressure : ℕ → ℝ) (measure : Plane) :
    (∑ edge ∈ Finset.range steps,
      (-((central edge + (pressure edge - commonPressure edge)) • measure) +
         (central edge + (pressure (edge + 1) - commonPressure edge)) • measure)) =
        (pressure steps - pressure 0) • measure := by
  calc
    _ = ∑ edge ∈ Finset.range steps, (pressure (edge + 1) - pressure edge) • measure := by
      apply Finset.sum_congr rfl
      intro edge _
      exact paired_hydrostatic_side_correction measure (central edge) (commonPressure edge)
        (pressure edge) (pressure (edge + 1))
    _ = _ := by rw [← Finset.sum_smul, Finset.sum_range_sub]

end GeoLean.Numerics.SurveyedPolygonHydrostatics
