import GeoLean.Minerals.R01.BlockPartition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-! Interpret the checked rational partition in three-dimensional product volume. -/

namespace GeoLean.Minerals.R01.BlockVolumeCoverage

open Set MeasureTheory
open GeoLean.Minerals.R01.BlockPartition (Box Block Contribution checkedPartition
  checked_partition_sound)
open GeoLean.FEM.ConservativeCellTransfer (Interval)

abbrev Point := ℝ × ℝ × ℝ

private def axisInterior (axis : Interval) : Set ℝ :=
  Ioo (axis.lower : ℝ) (axis.upper : ℝ)

def interior (box : Box) : Set Point :=
  axisInterior box.x ×ˢ (axisInterior box.y ×ˢ axisInterior box.z)

theorem measurable_interior (box : Box) : MeasurableSet (interior box) :=
  measurableSet_Ioo.prod (measurableSet_Ioo.prod measurableSet_Ioo)

private theorem cast_width (axis : Interval) :
    (axis.width : ℝ) = (axis.upper : ℝ) - (axis.lower : ℝ) := by
  simp [Interval.width]

/-- The real open box has the exact rational volume used in the producer. -/
theorem volume_interior {box : Box} (positive : box.Positive) :
    volume (interior box) = ENNReal.ofReal (box.volume : ℝ) := by
  obtain ⟨x, y, _⟩ := positive
  have widthX : (0 : ℝ) ≤ (box.x.width : ℝ) := by
    rw [cast_width]
    exact sub_nonneg.mpr (by exact_mod_cast x.le)
  have widthY : (0 : ℝ) ≤ (box.y.width : ℝ) := by
    rw [cast_width]
    exact sub_nonneg.mpr (by exact_mod_cast y.le)
  unfold interior axisInterior
  rw [Measure.volume_eq_prod ℝ (ℝ × ℝ), Measure.prod_prod,
    Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod,
    Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo]
  simp only [← cast_width]
  rw [← ENNReal.ofReal_mul widthY, ← ENNReal.ofReal_mul widthX]
  push_cast [Box.volume]
  congr 1
  ring

private theorem axis_clip (a b : Interval) :
    axisInterior ⟨max a.lower b.lower, min a.upper b.upper⟩ =
      axisInterior a ∩ axisInterior b := by
  ext point
  simp [axisInterior, Rat.cast_max, Rat.cast_min, and_assoc, and_left_comm]

/-- Clipping the rational chart gives the exact intersection of the real interiors. -/
theorem interior_clip (a b : Box) :
    interior (a.clip b) = interior a ∩ interior b := by
  have x : axisInterior (a.clip b).x = axisInterior a.x ∩ axisInterior b.x := axis_clip a.x b.x
  have y : axisInterior (a.clip b).y = axisInterior a.y ∩ axisInterior b.y := axis_clip a.y b.y
  have z : axisInterior (a.clip b).z = axisInterior a.z ∩ axisInterior b.z := axis_clip a.z b.z
  unfold interior
  rw [x, y, z]
  ext p
  simp [and_assoc, and_left_comm]

private theorem positive_of_interior {box : Box} {p : Point} (inside : p ∈ interior box) :
    box.Positive := by
  rcases p with ⟨x, y, z⟩
  change ((box.x.lower : ℝ) < x ∧ x < (box.x.upper : ℝ)) ∧
    ((box.y.lower : ℝ) < y ∧ y < (box.y.upper : ℝ)) ∧
    ((box.z.lower : ℝ) < z ∧ z < (box.z.upper : ℝ)) at inside
  obtain ⟨hx, hy, hz⟩ := inside
  refine ⟨?_, ?_, ?_⟩
  · exact_mod_cast hx.1.trans hx.2
  · exact_mod_cast hy.1.trans hy.2
  · exact_mod_cast hz.1.trans hz.2

/-- A failed positive-volume intersection rules out every common real interior point. -/
theorem disjoint_of_absent_intersection {a b : Box} (absent : a.intersection b = none) :
    Disjoint (interior a) (interior b) := by
  apply Set.disjoint_left.mpr
  intro p first second
  have inside : p ∈ interior (a.clip b) := by rw [interior_clip]; exact ⟨first, second⟩
  simp [Box.intersection, positive_of_interior inside] at absent

private theorem interior_of_selected_intersection {source target clipped : Box}
    (selected : source.intersection target = some clipped) :
    interior clipped = interior source ∩ interior target := by
  unfold Box.intersection at selected
  dsimp only at selected
  split at selected
  · rw [← Option.some.inj selected, interior_clip]
  · contradiction

def covered : List Box → Set Point
  | [] => ∅
  | first :: rest => interior first ∪ covered rest

theorem mem_covered_iff {p : Point} {boxes : List Box} :
    p ∈ covered boxes ↔ ∃ box ∈ boxes, p ∈ interior box := by
  induction boxes with
  | nil => simp [covered]
  | cons first rest ih =>
    change p ∈ interior first ∪ covered rest ↔ _
    rw [Set.mem_union, ih]
    constructor
    · rintro (one | ⟨box, present, inside⟩)
      · exact ⟨first, by simp, one⟩
      · exact ⟨box, List.mem_cons_of_mem _ present, inside⟩
    · rintro ⟨box, present, inside⟩
      rcases List.mem_cons.mp present with rfl | present
      · exact Or.inl inside
      · exact Or.inr ⟨box, present, inside⟩

theorem measurable_covered (boxes : List Box) : MeasurableSet (covered boxes) := by
  induction boxes with
  | nil => exact MeasurableSet.empty
  | cons first rest ih => exact (measurable_interior first).union ih

/-- Addition of volumes is justified by real set disjointness on the actual list of boxes. -/
theorem volume_covered {boxes : List Box}
    (positive : ∀ box ∈ boxes, box.Positive)
    (separated : boxes.Pairwise (fun a b => a.intersection b = none)) :
    volume (covered boxes) = ENNReal.ofReal (((boxes.map Box.volume).sum : ℚ) : ℝ) := by
  induction boxes with
  | nil => simp [covered]
  | cons first rest ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp separated
    have disjoint : Disjoint (interior first) (covered rest) := by
      apply Set.disjoint_left.mpr
      intro p inside inRest
      obtain ⟨other, member, inOther⟩ := mem_covered_iff.mp inRest
      exact Set.disjoint_left.mp (disjoint_of_absent_intersection (head other member)) inside inOther
    have headPositive := positive first (by simp)
    have restPositive : ∀ box ∈ rest, box.Positive :=
      fun box member => positive box (List.mem_cons_of_mem _ member)
    have tailNonnegative : 0 ≤ (rest.map Box.volume).sum :=
      List.sum_nonneg (fun weight member => by
        obtain ⟨other, present, rfl⟩ := List.mem_map.mp member
        exact (Box.volume_pos (restPositive other present)).le)
    have h₁ : (0 : ℝ) ≤ (first.volume : ℝ) := by
      exact_mod_cast (Box.volume_pos headPositive).le
    have h₂ : (0 : ℝ) ≤ (((rest.map Box.volume).sum : ℚ) : ℝ) := by
      exact_mod_cast tailNonnegative
    change volume (interior first ∪ covered rest) = _
    rw [measure_union disjoint (measurable_covered rest), volume_interior headPositive,
      ih restPositive tail, ← ENNReal.ofReal_add h₁ h₂]
    simp

/-- Containment, interior disjointness and exact total volume imply a null uncovered set. -/
theorem uncovered_volume_zero {target : Box} {boxes : List Box}
    (targetPositive : target.Positive) (positive : ∀ box ∈ boxes, box.Positive)
    (contained : ∀ box ∈ boxes, interior box ⊆ interior target)
    (separated : boxes.Pairwise (fun a b => a.intersection b = none))
    (exactTotal : (boxes.map Box.volume).sum = target.volume) :
    volume (interior target \ covered boxes) = 0 := by
  have included : covered boxes ⊆ interior target := by
    intro point pn
    obtain ⟨box, member, inside⟩ := mem_covered_iff.mp pn
    exact contained box member inside
  have fullVolume : volume (covered boxes) = volume (interior target) := by
    rw [volume_covered positive separated, exactTotal, volume_interior targetPositive]
  have finite : volume (covered boxes) ≠ ⊤ := by
    rw [fullVolume, volume_interior targetPositive]
    exact ENNReal.ofReal_ne_top
  rw [measure_diff included (measurable_covered boxes).nullMeasurableSet finite,
    fullVolume, tsub_self]

/-- The original rational partition check supplies all geometric premises for null coverage
    in the declared real coordinate chart. -/
theorem checked_partition_uncovered_volume_zero {target : Box} {blocks : List Block}
    {rows : List Contribution} (checked : checkedPartition target blocks = some rows) :
    volume (interior target \ covered (rows.map Contribution.bounds)) = 0 := by
  obtain ⟨_, separated, total, selected⟩ := checked_partition_sound checked
  have targetPositive : target.Positive := by
    unfold checkedPartition at checked
    split at checked
    · rename_i admitted
      exact admitted.1
    · contradiction
  have clipping {row : Contribution} (member : row ∈ rows) :
      ∃ block : Block, block.bounds.intersection target = some row.bounds ∧ row.bounds.Positive ∧
        row.bounds.volume = row.volumeM3 := by
    obtain ⟨block, _, _, projection⟩ := selected row member
    obtain ⟨exactBox, positive, volume, _, _⟩ := Block.project_clipping projection
    exact ⟨block, exactBox, positive, volume.symm⟩
  refine uncovered_volume_zero targetPositive ?_ ?_ (List.pairwise_map.mpr separated) ?_
  · intro box present
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp present
    obtain ⟨_, _, positive, _⟩ := clipping member
    exact positive
  · intro box present
    obtain ⟨row, member, rfl⟩ := List.mem_map.mp present
    obtain ⟨_, exactBox, _, _⟩ := clipping member
    rw [interior_of_selected_intersection exactBox]
    exact inter_subset_right
  · rw [List.map_map]
    suffices (rows.map (Box.volume ∘ Contribution.bounds)) = rows.map Contribution.volumeM3 by
      rw [this, total]
    refine List.map_congr_left fun _ member => ?_
    obtain ⟨_, _, _, exactVolume⟩ := clipping member
    exact exactVolume

/-- Almost every target-interior point lies in a checked contributing box interior. -/
theorem checked_partition_covers_ae {target : Box} {blocks : List Block}
    {rows : List Contribution} (checked : checkedPartition target blocks = some rows) :
    ∀ᵐ point ∂(volume : Measure Point), point ∈ interior target →
      ∃ row ∈ rows, point ∈ interior row.bounds := by
  rw [ae_iff]
  have same : {point : Point | ¬ (point ∈ interior target →
      ∃ row ∈ rows, point ∈ interior row.bounds)} =
      interior target \ covered (rows.map Contribution.bounds) := by
    ext point
    simp only [Set.mem_setOf_eq, Classical.not_imp, Set.mem_diff, mem_covered_iff, List.mem_map]
    constructor
    · intro notCovered
      refine ⟨notCovered.1, ?_⟩
      rintro ⟨box, ⟨row, member, rfl⟩, inside⟩
      exact notCovered.2 ⟨row, member, inside⟩
    · intro notCovered
      refine ⟨notCovered.1, ?_⟩
      rintro ⟨row, member, inside⟩
      exact notCovered.2 ⟨row.bounds, ⟨row, member, rfl⟩, inside⟩
  rw [same]
  exact checked_partition_uncovered_volume_zero checked

#print axioms volume_interior
#print axioms volume_covered
#print axioms uncovered_volume_zero
#print axioms checked_partition_uncovered_volume_zero
#print axioms checked_partition_covers_ae

end GeoLean.Minerals.R01.BlockVolumeCoverage
