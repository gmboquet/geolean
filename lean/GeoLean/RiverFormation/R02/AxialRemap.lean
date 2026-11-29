import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact axial overlap and grain stock for the registered constant-width Exner model. -/

namespace GeoLean.RiverFormation.R02.AxialRemap

open scoped BigOperators

structure Span where
  lower : ℚ
  upper : ℚ
  ordered : lower < upper
  deriving DecidableEq

def Span.length (span : Span) : ℚ := span.upper - span.lower

theorem Span.length_pos (span : Span) : 0 < span.length := sub_pos.mpr span.ordered

def Span.overlap (donor receiver : Span) : ℚ :=
  max 0 (min donor.upper receiver.upper - max donor.lower receiver.lower)

theorem Span.overlap_nonneg (donor receiver : Span) : 0 ≤ donor.overlap receiver := le_max_left _ _

private def Span.clip (span : Span) (position : ℚ) : ℚ := max span.lower (min span.upper position)

private theorem Span.clip_left (span : Span) {position : ℚ} (before : position ≤ span.lower) :
    span.clip position = span.lower := by
  exact max_eq_left ((min_le_right _ _).trans before)

private theorem Span.clip_right (span : Span) {position : ℚ} (after : span.upper ≤ position) :
    span.clip position = span.upper := by
  simp [Span.clip, min_eq_left after, max_eq_right span.ordered.le]

private theorem Span.overlap_eq_clip (donor receiver : Span) :
    donor.overlap receiver = donor.clip receiver.upper - donor.clip receiver.lower := by
  by_cases before : receiver.upper ≤ donor.lower
  · rw [donor.clip_left before, donor.clip_left (receiver.ordered.le.trans before), sub_self]
    exact max_eq_left (sub_nonpos.mpr ((min_le_right _ _).trans (before.trans (le_max_left _ _))))
  by_cases after : donor.upper ≤ receiver.lower
  · rw [donor.clip_right after, donor.clip_right (after.trans receiver.ordered.le), sub_self]
    exact max_eq_left (sub_nonpos.mpr ((min_le_left _ _).trans (after.trans (le_max_right _ _))))
  have upper : donor.lower ≤ min donor.upper receiver.upper :=
    le_min donor.ordered.le (lt_of_not_ge before).le
  have lower : receiver.lower ≤ donor.upper := (lt_of_not_ge after).le
  have intersects : max donor.lower receiver.lower ≤ min donor.upper receiver.upper :=
    max_le upper (le_min lower receiver.ordered.le)
  simp [Span.overlap, Span.clip, min_eq_right lower, max_eq_right upper,
    max_eq_right (sub_nonneg.mpr intersects)]

/-- A partition uses each right endpoint as the exact next left endpoint. -/
inductive Partition {α : Type} (support : α → Span) : ℚ → ℚ → List α → Prop
  | empty (atPosition : ℚ) : Partition support atPosition atPosition []
  | next (cell : α) {finish : ℚ} {rest : List α} :
      Partition support (support cell).upper finish rest →
      Partition support (support cell).lower finish (cell :: rest)

def Partition.check {α : Type} (support : α → Span) :
    (start finish : ℚ) → (cells : List α) → Option (PLift (Partition support start finish cells))
  | start, finish, [] =>
    if same : finish = start then some ⟨same.symm ▸ .empty start⟩ else none
  | start, finish, cell :: rest =>
    if starts : (support cell).lower = start then do
      let tail ← check support (support cell).upper finish rest
      return ⟨starts ▸ .next cell tail.down⟩
    else none

theorem Partition.ordered {α : Type} {support : α → Span} {start finish : ℚ} {cells : List α}
    (partition : Partition support start finish cells) : start ≤ finish := by
  induction partition with
  | empty => exact le_rfl
  | next cell _ tail => exact (support cell).ordered.le.trans tail

theorem Partition.cell_bounds {α : Type} {support : α → Span} {start finish : ℚ} {cells : List α}
    (partition : Partition support start finish cells) {cell : α} (member : cell ∈ cells) :
    start ≤ (support cell).lower ∧ (support cell).upper ≤ finish := by
  induction partition with
  | empty => simp at member
  | next first rest tail =>
    rcases List.mem_cons.mp member with rfl | inRest
    · exact ⟨le_rfl, rest.ordered⟩
    · obtain ⟨after, before⟩ := tail inRest
      exact ⟨(support first).ordered.le.trans after, before⟩

private theorem Partition.sum_overlap_clip {α : Type} {support : α → Span} {start finish : ℚ}
    {cells : List α} (partition : Partition support start finish cells) (donor : Span) :
    (cells.map fun cell => donor.overlap (support cell)).sum = donor.clip finish - donor.clip start := by
  induction partition with
  | empty => simp
  | next cell _ tail =>
    simp only [List.map_cons, List.sum_cons, donor.overlap_eq_clip (support cell), tail]
    ring

theorem Partition.sum_overlap {α : Type} {support : α → Span} {start finish : ℚ}
    {cells : List α} (partition : Partition support start finish cells) (donor : Span)
    (startsInside : start ≤ donor.lower) (endsInside : donor.upper ≤ finish) :
    (cells.map fun cell => donor.overlap (support cell)).sum = donor.length := by
  rw [partition.sum_overlap_clip donor, donor.clip_left startsInside, donor.clip_right endsInside, Span.length]

structure Chart (grains : ℕ) where
  reach : Span
  width : ℚ
  density : Fin grains → ℚ
  widthPositive : 0 < width
  densityPositive : ∀ grain, 0 < density grain

structure BedCell (grains : ℕ) where
  id : String
  span : Span
  thickness : ℚ
  porosity : ℚ
  fraction : Fin grains → ℚ
  thicknessNonnegative : 0 ≤ thickness
  porosityNonnegative : 0 ≤ porosity
  porosityBelowOne : porosity < 1
  fractionNonnegative : ∀ grain, 0 ≤ fraction grain
  fractionsClose : ∑ grain, fraction grain = 1

structure Inventory {grains : ℕ} (chart : Chart grains) where
  time : ℚ
  cells : List (BedCell grains)
  unique : (cells.map BedCell.id).Nodup
  partition : Partition BedCell.span chart.reach.lower chart.reach.upper cells

variable {grains : ℕ}

/-- Uniform solid mass per axial metre for one grain in a donor cell. -/
def BedCell.linearDensity (chart : Chart grains) (cell : BedCell grains) (grain : Fin grains) : ℚ :=
  chart.width * cell.thickness * (1 - cell.porosity) * cell.fraction grain * chart.density grain

theorem BedCell.linearDensity_nonneg (chart : Chart grains) (cell : BedCell grains) (grain : Fin grains) :
    0 ≤ cell.linearDensity chart grain := by
  unfold BedCell.linearDensity
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg chart.widthPositive.le cell.thicknessNonnegative)
    (sub_nonneg.mpr cell.porosityBelowOne.le)) (cell.fractionNonnegative grain)) (chart.densityPositive grain).le

def BedCell.mass (chart : Chart grains) (cell : BedCell grains) (grain : Fin grains) : ℚ :=
  cell.linearDensity chart grain * cell.span.length

def BedCell.transfer (chart : Chart grains) (donor : BedCell grains) (receiver : Span) (grain : Fin grains) : ℚ :=
  donor.linearDensity chart grain * donor.span.overlap receiver

/-- Multiplying by the exact overlap fraction implements the uniform donor mass integral. -/
theorem BedCell.transfer_eq_share (chart : Chart grains) (donor : BedCell grains)
    (receiver : Span) (grain : Fin grains) :
    donor.transfer chart receiver grain = donor.mass chart grain * (donor.span.overlap receiver / donor.span.length) := by
  unfold BedCell.transfer BedCell.mass
  field_simp [donor.span.length_pos.ne']

def Inventory.remapped (chart : Chart grains) (opening : Inventory chart) (receiver : Span) (grain : Fin grains) : ℚ :=
  (opening.cells.map fun donor => donor.transfer chart receiver grain).sum

def Inventory.total (chart : Chart grains) (inventory : Inventory chart) (grain : Fin grains) : ℚ :=
  (inventory.cells.map fun cell => cell.mass chart grain).sum

theorem Inventory.remapped_nonneg (chart : Chart grains) (opening : Inventory chart)
    (receiver : Span) (grain : Fin grains) : 0 ≤ opening.remapped chart receiver grain := by
  unfold Inventory.remapped
  apply List.sum_nonneg
  intro amount member
  obtain ⟨donor, _, rfl⟩ := List.mem_map.mp member
  exact mul_nonneg (donor.linearDensity_nonneg chart grain) (donor.span.overlap_nonneg receiver)

private theorem sum_map_swap {α β : Type} (xs : List α) (ys : List β) (amount : α → β → ℚ) :
    (ys.map fun y => (xs.map fun x => amount x y).sum).sum =
      (xs.map fun x => (ys.map (amount x)).sum).sum := by
  induction xs with
  | nil => simp
  | cons x rest tail =>
    simp only [List.map_cons, List.sum_cons, List.sum_map_add, tail]

/-- Every receiving partition of the original reach preserves total opening mass for each grain. -/
theorem Inventory.remap_conserves (chart : Chart grains) (opening closing : Inventory chart) (grain : Fin grains) :
    (closing.cells.map fun receiver => opening.remapped chart receiver.span grain).sum = opening.total chart grain := by
  unfold Inventory.remapped Inventory.total
  rw [sum_map_swap opening.cells closing.cells (fun donor receiver => donor.transfer chart receiver.span grain)]
  congr 1
  apply List.map_congr_left
  intro donor member
  obtain ⟨left, right⟩ := opening.partition.cell_bounds member
  simp only [BedCell.transfer, BedCell.mass, List.sum_map_mul_left,
    closing.partition.sum_overlap donor.span left right]

end GeoLean.RiverFormation.R02.AxialRemap
