import GeoLean.UQ.RobustSource
import GeoLean.General.ScientificTypes

/-! Exact continuous-domain partitions for a piecewise quadratic objective. -/
namespace GeoLean.UQ.PartitionedDualDomain

open GeoLean.General (SourceIndex)
open GeoLean.UQ.ForwardSource (Interval)
open GeoLean.UQ.RobustSource (Quadratic quadraticReal)
open Set

structure Cell where
  original : SourceIndex
  interval : Interval
  objective : Quadratic
  deriving DecidableEq

def Cell.region (cell : Cell) : Set ℝ :=
  Icc (cell.interval.lower : ℝ) (cell.interval.upper : ℝ)

/-- Consecutive closed cells have exact shared endpoints, positive width,
and collectively reach the registered closing coordinate. -/
def Chain (opening closing : ℚ) : List Cell → Prop
  | [] => opening = closing
  | cell :: rest =>
    cell.interval.lower = opening ∧ opening < cell.interval.upper ∧ Chain cell.interval.upper closing rest

instance (opening closing : ℚ) (cells : List Cell) : Decidable (Chain opening closing cells) := by
  induction cells generalizing opening with
  | nil => unfold Chain; infer_instance
  | cons cell rest decideRest =>
    unfold Chain
    letI := decideRest cell.interval.upper
    infer_instance

theorem Chain.ordered_endpoints {opening closing : ℚ} {cells : List Cell}
    (chain : Chain opening closing cells) : opening ≤ closing := by
  induction cells generalizing opening with
  | nil => exact le_of_eq chain
  | cons cell rest ih => exact chain.2.1.le.trans (ih chain.2.2)

theorem Chain.cover {opening closing : ℚ} {cells : List Cell}
    (chain : Chain opening closing cells) (width : opening < closing)
    {point : ℝ} (inside : point ∈ Icc (opening : ℝ) (closing : ℝ)) :
    ∃ cell ∈ cells, point ∈ cell.region := by
  induction cells generalizing opening with
  | nil =>
    have collapsed : opening = closing := chain
    exact False.elim (width.ne collapsed)
  | cons cell rest ih =>
    rcases chain with ⟨lower, _, tail⟩
    by_cases inFirst : point ≤ (cell.interval.upper : ℝ)
    · refine ⟨cell, List.mem_cons_self, ?_, inFirst⟩
      change (cell.interval.lower : ℝ) ≤ point
      simpa only [lower] using inside.1
    · have remaining : (cell.interval.upper : ℝ) < point := lt_of_not_ge inFirst
      have tailWidth : cell.interval.upper < closing := by exact_mod_cast remaining.trans_le inside.2
      obtain ⟨later, retained, inLater⟩ := ih tail tailWidth ⟨remaining.le, inside.2⟩
      exact ⟨later, List.mem_cons_of_mem _ retained, inLater⟩

/-- On a shared point, both adjacent polynomials give one value even when
an admitted probability measure places mass at an endpoint. -/
def Seams : List Cell → Prop
  | [] | [_] => True
  | first :: second :: rest =>
    first.objective.eval first.interval.upper = second.objective.eval second.interval.lower ∧ Seams (second :: rest)

instance (cells : List Cell) : Decidable (Seams cells) := by
  induction cells with
  | nil => change Decidable True; infer_instance
  | cons first rest tail =>
    cases rest with
    | nil => change Decidable True; infer_instance
    | cons second later =>
      change Decidable (_ ∧ Seams (second :: later))
      letI := tail
      infer_instance

theorem Seams.agree_over_reals {first second : Cell} {rest : List Cell}
    (checked : Seams (first :: second :: rest)) :
    quadraticReal first.objective (first.interval.upper : ℝ) =
      quadraticReal second.objective (second.interval.lower : ℝ) := by
  have same := (show first.objective.eval first.interval.upper = second.objective.eval second.interval.lower
    from checked.1)
  unfold quadraticReal
  unfold Quadratic.eval at same
  exact_mod_cast same

structure Partition where
  domain : Interval
  cells : List Cell
  deriving DecidableEq

def Partition.Valid (partition : Partition) : Prop :=
  partition.domain.lower < partition.domain.upper ∧
    Chain partition.domain.lower partition.domain.upper partition.cells ∧
    (partition.cells.map (fun cell => cell.original.digest)).Nodup ∧ Seams partition.cells

instance (partition : Partition) : Decidable partition.Valid := by
  unfold Partition.Valid
  infer_instance

abbrev Parameters (partition : Partition) :=
  Icc (partition.domain.lower : ℝ) (partition.domain.upper : ℝ)

theorem Partition.retains_each_real_point {partition : Partition} (valid : partition.Valid)
    (point : Parameters partition) : ∃ cell ∈ partition.cells, (point : ℝ) ∈ cell.region :=
  Chain.cover valid.2.1 valid.1 point.property

theorem Partition.no_empty_cover {partition : Partition} (valid : partition.Valid) : partition.cells ≠ [] := by
  intro omitted
  have complete := valid.2.1
  rw [omitted, Chain] at complete
  exact valid.1.ne complete

#print axioms Chain.ordered_endpoints
#print axioms Chain.cover
#print axioms Seams.agree_over_reals
#print axioms Partition.retains_each_real_point
#print axioms Partition.no_empty_cover

end GeoLean.UQ.PartitionedDualDomain
