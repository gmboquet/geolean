import GeoLean.General.ScientificTypes
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Finite sediment accounting on a fixed directed reach network.
The selected site, grain fraction, stock and mass flux projections are
premises from original registered materials. -/
namespace GeoLean.RiverFormation.R02.NetworkSediment

open GeoLean.General (SourceIndex)

inductive ReachKind where
  | bedrock
  | alluvial
  deriving DecidableEq

structure Reach where
  id : String
  kind : ReachKind
  opening : ℚ
  closing : ℚ
  boundaryIn : ℚ
  boundaryOut : ℚ
  localSupply : ℚ
  deriving DecidableEq

def Reach.Admissible (reach : Reach) : Prop :=
  reach.id ≠ "" ∧ 0 ≤ reach.opening ∧ 0 ≤ reach.closing ∧ 0 ≤ reach.boundaryIn ∧
    0 ≤ reach.boundaryOut ∧ 0 ≤ reach.localSupply

instance (reach : Reach) : Decidable reach.Admissible := by
  unfold Reach.Admissible
  infer_instance

def Reach.boundaryResidual (reach : Reach) : ℚ :=
  reach.boundaryIn + reach.localSupply - reach.boundaryOut - (reach.closing - reach.opening)

structure Transfer where
  id : String
  donor : String
  receiver : String
  mass : ℚ
  deriving DecidableEq

def Transfer.Valid (edge : Transfer) (roster : List String) : Prop :=
  (edge.donor ∈ roster ∧ edge.receiver ∈ roster) ∧
    edge.id ≠ "" ∧ edge.donor ≠ edge.receiver ∧ 0 ≤ edge.mass

instance (edge : Transfer) (roster : List String) : Decidable (edge.Valid roster) := by
  unfold Transfer.Valid
  infer_instance

def Transfer.net (edge : Transfer) (reach : String) : ℚ :=
  (if reach = edge.receiver then edge.mass else 0) - (if reach = edge.donor then edge.mass else 0)

def internalNet (edges : List Transfer) (reach : Reach) : ℚ :=
  (edges.map fun edge => edge.net reach.id).sum

private theorem sum_matching_mass (roster : List String) (key : String) (mass : ℚ)
    (unique : roster.Nodup) :
    (roster.map fun name => if name = key then mass else 0).sum =
      if key ∈ roster then mass else 0 := by
  induction roster with
  | nil => simp
  | cons name rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    by_cases same : name = key
    · subst name
      simp [ih tail, fresh]
    · simp [ih tail, same, Ne.symm same]

private theorem sum_map_sub (rows : List α) (first second : α → ℚ) :
    (rows.map fun row => first row - second row).sum = (rows.map first).sum - (rows.map second).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem Transfer.cancels_in_roster (edge : Transfer) (roster : List String) (unique : roster.Nodup)
    (donor : edge.donor ∈ roster) (receiver : edge.receiver ∈ roster) :
    (roster.map edge.net).sum = 0 := by
  change (roster.map fun reach => (if reach = edge.receiver then edge.mass else 0) -
    (if reach = edge.donor then edge.mass else 0)).sum = 0
  rw [sum_map_sub, sum_matching_mass roster edge.receiver edge.mass unique,
    sum_matching_mass roster edge.donor edge.mass unique, if_pos receiver, if_pos donor, sub_self]

theorem internal_transfers_cancel (reaches : List Reach) (edges : List Transfer)
    (unique : (reaches.map Reach.id).Nodup)
    (closed : ∀ edge ∈ edges, edge.donor ∈ reaches.map Reach.id ∧ edge.receiver ∈ reaches.map Reach.id) :
    (reaches.map (internalNet edges)).sum = 0 := by
  induction edges with
  | nil => exact (List.sum_map_zero : (reaches.map fun _ => (0 : ℚ)).sum = 0)
  | cons edge rest ih =>
    have endpoints := closed edge (by simp)
    have headZero := edge.cancels_in_roster _ unique endpoints.1 endpoints.2
    have tailZero := ih fun next member => closed next (List.mem_cons_of_mem edge member)
    have headRows : (reaches.map fun reach => edge.net reach.id).sum = 0 := by
      simpa only [List.map_map, Function.comp_apply] using headZero
    change (reaches.map fun reach => edge.net reach.id + internalNet rest reach).sum = 0
    rw [List.sum_map_add, headRows, tailZero, add_zero]

structure ReachReport where
  id : String
  netInternal : ℚ
  residual : ℚ
  withinTolerance : Bool
  deriving DecidableEq

def Reach.report (reach : Reach) (edges : List Transfer) (tolerance : ℚ) : ReachReport :=
  let inward := internalNet edges reach
  let residual := reach.boundaryResidual + inward
  ⟨reach.id, inward, residual, decide (|residual| ≤ tolerance)⟩

structure Report where
  reaches : List ReachReport
  networkResidual : ℚ
  networkWithinTolerance : Bool
  allReachesWithinTolerance : Bool
  deriving DecidableEq

def summarize (reaches : List Reach) (edges : List Transfer) (tolerance : ℚ) : Report :=
  let reports := reaches.map fun reach => reach.report edges tolerance
  let total := (reports.map ReachReport.residual).sum
  ⟨reports, total, decide (|total| ≤ tolerance), reports.all ReachReport.withinTolerance⟩

structure Origins where
  chart : SourceIndex
  roster : SourceIndex
  stockAndBoundary : SourceIndex
  faces : SourceIndex
  report : SourceIndex
  grain : String
  start : ℚ
  finish : ℚ
  deriving DecidableEq

structure Selection where
  origins : Origins
  reaches : List Reach
  edges : List Transfer
  tolerance : ℚ
  report : Report
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  (selected.origins.grain ≠ "" ∧ selected.origins.start < selected.origins.finish ∧
    0 ≤ selected.tolerance ∧ selected.reaches ≠ [] ∧ (selected.edges.map Transfer.id).Nodup) ∧
  ((selected.reaches.map Reach.id).Nodup ∧ ∀ reach ∈ selected.reaches, reach.Admissible) ∧
  (∀ edge ∈ selected.edges, edge.Valid (selected.reaches.map Reach.id)) ∧
  selected.report = summarize selected.reaches selected.edges selected.tolerance

instance (selected : Selection) : Decidable selected.Valid := by
  unfold Selection.Valid
  infer_instance

structure Checked (selected received : Selection) : Type where
  original : received = selected
  valid : selected.Valid

def check (selected received : Selection) : Option (Checked selected received) :=
  if valid : received = selected ∧ selected.Valid then some ⟨valid.1, valid.2⟩ else none

theorem check_accepts (selected received : Selection) :
    (check selected received).isSome = true ↔ received = selected ∧ selected.Valid := by
  unfold check
  split <;> simp_all

private theorem boundary_balance (reaches : List Reach) :
    (reaches.map Reach.boundaryResidual).sum =
      (reaches.map Reach.boundaryIn).sum + (reaches.map Reach.localSupply).sum -
      (reaches.map Reach.boundaryOut).sum - ((reaches.map Reach.closing).sum - (reaches.map Reach.opening).sum) := by
  induction reaches with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons, Reach.boundaryResidual]
    linear_combination ih

theorem Checked.network_residual_identity {selected received : Selection}
    (checked : Checked selected received) :
    received.report.networkResidual =
      (selected.reaches.map Reach.boundaryIn).sum + (selected.reaches.map Reach.localSupply).sum -
        (selected.reaches.map Reach.boundaryOut).sum -
          ((selected.reaches.map Reach.closing).sum - (selected.reaches.map Reach.opening).sum) := by
  rw [checked.original, checked.valid.2.2.2]
  have cancel := internal_transfers_cancel selected.reaches selected.edges checked.valid.2.1.1
    (fun edge member => (checked.valid.2.2.1 edge member).1)
  change (((selected.reaches.map fun reach => reach.report selected.edges selected.tolerance).map
    ReachReport.residual).sum) = _
  rw [List.map_map]
  change (selected.reaches.map fun reach => reach.boundaryResidual + internalNet selected.edges reach).sum = _
  rw [List.sum_map_add, cancel, add_zero, boundary_balance]

theorem Checked.local_adverse_survives {selected received : Selection} (checked : Checked selected received)
    {reach : Reach} (member : reach ∈ selected.reaches)
    (adverse : selected.tolerance < |reach.boundaryResidual + internalNet selected.edges reach|) :
    reach.report selected.edges selected.tolerance ∈ received.report.reaches ∧
      received.report.allReachesWithinTolerance = false := by
  rw [checked.original, checked.valid.2.2.2]
  have present : reach.report selected.edges selected.tolerance ∈
      selected.reaches.map (fun item => item.report selected.edges selected.tolerance) :=
    List.mem_map.mpr ⟨reach, member, rfl⟩
  refine ⟨present, ?_⟩
  change ((selected.reaches.map fun item => item.report selected.edges selected.tolerance).all
    ReachReport.withinTolerance) = false
  apply Bool.eq_false_iff.mpr
  intro all
  exact (not_le_of_gt adverse) (of_decide_eq_true (List.all_eq_true.mp all _ present))

#print axioms Transfer.cancels_in_roster
#print axioms internal_transfers_cancel
#print axioms check_accepts
#print axioms Checked.network_residual_identity
#print axioms Checked.local_adverse_survives

end GeoLean.RiverFormation.R02.NetworkSediment
