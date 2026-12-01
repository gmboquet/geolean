import GeoLean.FEM.ConservativeCellTransfer
import GeoLean.Minerals.R01.GradeTonnage
import Mathlib.Tactic.Linarith

/-! Exact box clipping and nonnegative mass bands used by the registered Minerals R01 producer. -/
namespace GeoLean.Minerals.R01.BlockPartition

open GeoLean.FEM.ConservativeCellTransfer (Interval)
open GeoLean.Minerals.R01.GradeTonnage (Band)

structure Box where
  x : Interval
  y : Interval
  z : Interval
  deriving DecidableEq

def Box.Positive (box : Box) : Prop :=
  box.x.lower < box.x.upper ∧ box.y.lower < box.y.upper ∧ box.z.lower < box.z.upper

instance (box : Box) : Decidable box.Positive := by
  unfold Box.Positive
  infer_instance

def Box.Interior (box : Box) (x y z : ℚ) : Prop :=
  (box.x.lower < x ∧ x < box.x.upper) ∧
  (box.y.lower < y ∧ y < box.y.upper) ∧
  (box.z.lower < z ∧ z < box.z.upper)

def Box.volume (box : Box) : ℚ := box.x.width * box.y.width * box.z.width

theorem Box.volume_pos {box : Box} (positive : box.Positive) : 0 < box.volume := by
  obtain ⟨x, y, z⟩ := positive
  exact mul_pos (mul_pos (sub_pos.mpr x) (sub_pos.mpr y)) (sub_pos.mpr z)

private def clipAxis (a b : Interval) : Interval :=
  ⟨max a.lower b.lower, min a.upper b.upper⟩

def Box.clip (a b : Box) : Box :=
  ⟨clipAxis a.x b.x, clipAxis a.y b.y, clipAxis a.z b.z⟩

def Box.intersection (a b : Box) : Option Box :=
  let clipped := a.clip b
  if clipped.Positive then some clipped else none

theorem Box.clip_interior (a b : Box) (x y z : ℚ) :
    (a.clip b).Interior x y z ↔ a.Interior x y z ∧ b.Interior x y z := by
  simp only [Box.clip, Box.Interior, clipAxis, max_lt_iff, lt_min_iff]
  tauto

theorem Box.intersection_exact {a b clipped : Box} (selected : a.intersection b = some clipped) :
    clipped.Positive ∧ ∀ x y z, clipped.Interior x y z ↔ a.Interior x y z ∧ b.Interior x y z := by
  unfold Box.intersection at selected
  dsimp only at selected
  split at selected
  · rename_i positive
    have same := Option.some.inj selected
    subst clipped
    exact ⟨positive, a.clip_interior b⟩
  · contradiction

theorem Box.no_intersection_disjoint {a b : Box} (absent : a.intersection b = none) :
    ∀ x y z, a.Interior x y z → ¬ b.Interior x y z := by
  intro x y z left right
  have ⟨hx, hy, hz⟩ := (a.clip_interior b x y z).mpr ⟨left, right⟩
  have positive : (a.clip b).Positive := ⟨hx.1.trans hx.2, hy.1.trans hy.2, hz.1.trans hz.2⟩
  simp [Box.intersection, positive] at absent

structure Block where
  name : String
  material : String
  bounds : Box
  density : Band
  grade : Band

def Block.Valid (block : Block) : Prop :=
  block.bounds.Positive ∧ 0 < block.density.lower ∧ block.density.lower ≤ block.density.upper ∧
    block.grade.ValidGrade

instance (block : Block) : Decidable block.Valid := by
  unfold Block.Valid
  infer_instance

structure Contribution where
  name : String
  material : String
  bounds : Box
  volumeM3 : ℚ
  dryKg : Band
  grade : Band
  commodityKg : Band
  deriving DecidableEq

def Block.project (block : Block) (target : Box) : Option Contribution := do
  let clipped ← block.bounds.intersection target
  let vol := clipped.volume
  let dry : Band := ⟨vol * block.density.lower, vol * block.density.upper⟩
  return ⟨block.name, block.material, clipped, vol, dry, block.grade,
    ⟨dry.lower * block.grade.lower, dry.upper * block.grade.upper⟩⟩

theorem Block.project_clipping {block : Block} {target : Box} {result : Contribution}
    (recorded : block.project target = some result) :
    block.bounds.intersection target = some result.bounds ∧ result.bounds.Positive ∧
      result.volumeM3 = result.bounds.volume ∧ result.name = block.name ∧ result.material = block.material := by
  unfold Block.project at recorded
  obtain ⟨clipped, chosen, checked⟩ := Option.bind_eq_some_iff.mp recorded
  cases checked
  exact ⟨chosen, (Box.intersection_exact chosen).1, rfl, rfl, rfl⟩

theorem Block.project_mass {block : Block} {target : Box} {result : Contribution} {density grade : ℚ}
    (valid : block.Valid) (densityEnclosed : block.density.Contains density)
    (gradeEnclosed : block.grade.Contains grade) (recorded : block.project target = some result) :
    result.dryKg.Contains (result.volumeM3 * density) ∧
      result.commodityKg.Contains (result.volumeM3 * density * grade) := by
  unfold Block.project at recorded
  obtain ⟨clipped, chosen, checked⟩ := Option.bind_eq_some_iff.mp recorded
  cases checked
  have vol := Box.volume_pos (Box.intersection_exact chosen).1
  have dryLower : clipped.volume * block.density.lower ≤ clipped.volume * density :=
    mul_le_mul_of_nonneg_left densityEnclosed.1 vol.le
  have dryUpper : clipped.volume * density ≤ clipped.volume * block.density.upper :=
    mul_le_mul_of_nonneg_left densityEnclosed.2 vol.le
  refine ⟨⟨dryLower, dryUpper⟩, ?_, ?_⟩
  · exact mul_le_mul dryLower gradeEnclosed.1 valid.2.2.2.1
      (mul_nonneg vol.le (valid.2.1.le.trans densityEnclosed.1))
  · exact mul_le_mul dryUpper gradeEnclosed.2 (valid.2.2.2.1.trans gradeEnclosed.1)
      (mul_nonneg vol.le (valid.2.1.le.trans valid.2.2.1))

def selected (target : Box) (blocks : List Block) : List Contribution :=
  blocks.filterMap (fun block => block.project target)

private def ValidSources (target : Box) (blocks : List Block) : Prop :=
  target.Positive ∧ 0 < blocks.length ∧ blocks.length ≤ 128 ∧
    (blocks.map Block.name).Nodup ∧ blocks.all (fun block => decide block.Valid) = true

private instance (target : Box) (blocks : List Block) : Decidable (ValidSources target blocks) := by
  unfold ValidSources
  infer_instance

def Disjoint (a b : Contribution) : Prop := a.bounds.intersection b.bounds = none

instance (a b : Contribution) : Decidable (Disjoint a b) := by
  unfold Disjoint
  infer_instance

def checkedPartition (target : Box) (blocks : List Block) : Option (List Contribution) :=
  if ValidSources target blocks then
    let rows := selected target blocks
    if rows.Pairwise Disjoint ∧ (rows.map Contribution.volumeM3).sum = target.volume then
      some rows
    else none
  else none

theorem checked_partition_sound {target : Box} {blocks : List Block} {rows : List Contribution}
    (checked : checkedPartition target blocks = some rows) :
    rows = selected target blocks ∧ rows.Pairwise Disjoint ∧
      (rows.map Contribution.volumeM3).sum = target.volume ∧
      ∀ row ∈ rows, ∃ block ∈ blocks, block.Valid ∧ block.project target = some row := by
  unfold checkedPartition at checked
  split at checked
  · rename_i sources
    dsimp only at checked
    split at checked
    · rename_i geometry
      have same := Option.some.inj checked
      subst rows
      refine ⟨rfl, geometry.1, geometry.2, ?_⟩
      intro row member
      obtain ⟨block, present, projected⟩ := List.mem_filterMap.mp member
      exact ⟨block, present, of_decide_eq_true (List.all_eq_true.mp sources.2.2.2.2 block present), projected⟩
    · contradiction
  · contradiction

/-- Sum exact kilograms before the fixed kilograms-to-tonnes conversion. -/
def tonnes (bands : List Band) : Band :=
  let total := bands.foldr Band.plus ⟨0, 0⟩
  ⟨total.lower / 1000, total.upper / 1000⟩

theorem tonnes_encloses {bands : List Band} {actualKg : List ℚ}
    (enclosed : List.Forall₂ Band.Contains bands actualKg) :
    (tonnes bands).Contains (actualKg.sum / 1000) := by
  have summed : (bands.foldr Band.plus ⟨0, 0⟩).Contains actualKg.sum := by
    induction enclosed with
    | nil => exact ⟨le_rfl, le_rfl⟩
    | cons within _ ih => exact Band.plus_covers within ih
  exact ⟨div_le_div_of_nonneg_right summed.1 (by norm_num),
    div_le_div_of_nonneg_right summed.2 (by norm_num)⟩

#print axioms Box.intersection_exact
#print axioms Box.no_intersection_disjoint
#print axioms Block.project_mass
#print axioms checked_partition_sound
#print axioms tonnes_encloses

end GeoLean.Minerals.R01.BlockPartition
