import GeoLean.General.ScientificTypes
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Accounting for one registered sediment-stock remap across changed
support. Physical overlap, the recorded event time, and measured mass
correspondence are premises from the selected originals. -/
namespace GeoLean.RiverFormation.R04.RemappedStock

open GeoLean.General (SourceIndex)

structure Allocation where
  receiver : String
  mass : ℚ
  deriving DecidableEq

structure Donor where
  id : String
  opening : ℚ
  removed : ℚ
  eligible : List String
  allocations : List Allocation
  deriving DecidableEq

def Donor.Balanced (donor : Donor) : Prop :=
  (donor.allocations.map Allocation.mass).sum + donor.removed = donor.opening

def Donor.Admissible (donor : Donor) (roster : List String) : Prop :=
  (donor.id ≠ "" ∧ 0 ≤ donor.opening ∧ 0 ≤ donor.removed ∧
    donor.eligible.Nodup ∧ (donor.allocations.map Allocation.receiver).Nodup) ∧
  (∀ allocation ∈ donor.allocations,
    allocation.receiver ∈ roster ∧ allocation.receiver ∈ donor.eligible ∧ 0 ≤ allocation.mass) ∧
  donor.Balanced

instance (donor : Donor) (roster : List String) : Decidable (donor.Admissible roster) := by
  unfold Donor.Admissible Donor.Balanced
  infer_instance

structure Receiver where
  id : String
  added : ℚ
  measuredClosing : ℚ
  deriving DecidableEq

def Receiver.Admissible (receiver : Receiver) : Prop :=
  receiver.id ≠ "" ∧ 0 ≤ receiver.added ∧ 0 ≤ receiver.measuredClosing

instance (receiver : Receiver) : Decidable receiver.Admissible := by
  unfold Receiver.Admissible
  infer_instance

def retained (allocations : List Allocation) (receiver : String) : ℚ :=
  (allocations.map fun item => if receiver = item.receiver then item.mass else 0).sum

private theorem credit_once (roster : List String) (receiver : String) (mass : ℚ)
    (unique : roster.Nodup) :
    (roster.map fun name => if name = receiver then mass else 0).sum =
      if receiver ∈ roster then mass else 0 := by
  induction roster with
  | nil => simp
  | cons name tail ih =>
    obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
    by_cases same : name = receiver
    · subst name
      simp [ih tailUnique, fresh]
    · simp [ih tailUnique, same, Ne.symm same]

theorem sum_registered_credits (roster : List String) (allocated : List Allocation)
    (unique : roster.Nodup) (registered : ∀ item ∈ allocated, item.receiver ∈ roster) :
    (roster.map (retained allocated)).sum = (allocated.map Allocation.mass).sum := by
  induction allocated with
  | nil => exact (List.sum_map_zero : (roster.map fun _ => (0 : ℚ)).sum = 0)
  | cons item rest ih =>
    have seen := registered item (by simp)
    have tail := ih fun next member => registered next (List.mem_cons_of_mem item member)
    change (roster.map (fun receiver => (if receiver = item.receiver then item.mass else 0) +
      retained rest receiver)).sum = item.mass + (rest.map Allocation.mass).sum
    rw [List.sum_map_add, credit_once roster item.receiver item.mass unique, if_pos seen, tail]

theorem donor_stock_identity (donors : List Donor) (balanced : ∀ donor ∈ donors, donor.Balanced) :
    ((donors.flatMap Donor.allocations).map Allocation.mass).sum =
      (donors.map Donor.opening).sum - (donors.map Donor.removed).sum := by
  induction donors with
  | nil => simp
  | cons donor rest ih =>
    have exactDonor := balanced donor (by simp)
    change (donor.allocations.map Allocation.mass).sum + donor.removed = donor.opening at exactDonor
    have tail := ih fun next member => balanced next (List.mem_cons_of_mem donor member)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    linear_combination exactDonor + tail

structure ReceiverReport where
  id : String
  retained : ℚ
  added : ℚ
  measuredClosing : ℚ
  residual : ℚ
  withinTolerance : Bool
  deriving DecidableEq

def Receiver.report (receiver : Receiver) (allocated : List Allocation) (tolerance : ℚ) : ReceiverReport :=
  let carried := retained allocated receiver.id
  let residual := receiver.measuredClosing - (carried + receiver.added)
  ⟨receiver.id, carried, receiver.added, receiver.measuredClosing, residual, decide (|residual| ≤ tolerance)⟩

structure Report where
  receivers : List ReceiverReport
  combinedResidual : ℚ
  combinedWithinTolerance : Bool
  allReceiversWithinTolerance : Bool
  deriving DecidableEq

def summarize (donors : List Donor) (receivers : List Receiver) (tolerance : ℚ) : Report :=
  let allocated := donors.flatMap Donor.allocations
  let reports := receivers.map fun receiver => receiver.report allocated tolerance
  let total := (reports.map ReceiverReport.residual).sum
  ⟨reports, total, decide (|total| ≤ tolerance), reports.all ReceiverReport.withinTolerance⟩

structure Origins where
  event : SourceIndex
  priorSupport : SourceIndex
  receiverSupport : SourceIndex
  routeRoster : SourceIndex
  donorStocks : SourceIndex
  allocationMasses : SourceIndex
  receiverObservation : SourceIndex
  report : SourceIndex
  context : String
  grain : String
  before : ℚ
  transition : ℚ
  after : ℚ
  deriving DecidableEq

structure Selection where
  origins : Origins
  donors : List Donor
  receivers : List Receiver
  tolerance : ℚ
  report : Report
  deriving DecidableEq

def Selection.Valid (selected : Selection) : Prop :=
  (selected.origins.context ≠ "" ∧ selected.origins.grain ≠ "" ∧
    selected.origins.before < selected.origins.transition ∧ selected.origins.transition < selected.origins.after ∧
    selected.origins.priorSupport ≠ selected.origins.receiverSupport ∧ 0 ≤ selected.tolerance) ∧
  (selected.donors ≠ [] ∧ (selected.donors.map Donor.id).Nodup ∧
    ∀ donor ∈ selected.donors, donor.Admissible (selected.receivers.map Receiver.id)) ∧
  (selected.receivers ≠ [] ∧ (selected.receivers.map Receiver.id).Nodup ∧
    ∀ receiver ∈ selected.receivers, receiver.Admissible) ∧
  selected.report = summarize selected.donors selected.receivers selected.tolerance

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

private theorem sum_map_sub (rows : List α) (left right : α → ℚ) :
    (rows.map fun row => left row - right row).sum = (rows.map left).sum - (rows.map right).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem Checked.receiver_residual_identity {selected received : Selection}
    (checked : Checked selected received) :
    received.report.combinedResidual =
      (selected.receivers.map Receiver.measuredClosing).sum - (selected.donors.map Donor.opening).sum +
        (selected.donors.map Donor.removed).sum - (selected.receivers.map Receiver.added).sum := by
  rw [checked.original, checked.valid.2.2.2]
  let allocated := selected.donors.flatMap Donor.allocations
  have registered (item : Allocation) (member : item ∈ allocated) :
      item.receiver ∈ selected.receivers.map Receiver.id := by
    obtain ⟨donor, donorMember, allocationMember⟩ := List.mem_flatMap.mp member
    exact ((checked.valid.2.1.2.2 donor donorMember).2.1 item allocationMember).1
  have credits := sum_registered_credits _ allocated checked.valid.2.2.1.2.1 registered
  have carried := donor_stock_identity selected.donors (fun donor member =>
    (checked.valid.2.1.2.2 donor member).2.2)
  change ((selected.receivers.map fun receiver => receiver.report allocated selected.tolerance).map
    ReceiverReport.residual).sum = _
  rw [List.map_map]
  change (selected.receivers.map fun receiver =>
    receiver.measuredClosing - (retained allocated receiver.id + receiver.added)).sum = _
  rw [sum_map_sub, List.sum_map_add]
  have receiverCredits : (selected.receivers.map fun receiver => retained allocated receiver.id).sum =
      (allocated.map Allocation.mass).sum := by
    simpa only [List.map_map, Function.comp_apply] using credits
  rw [receiverCredits]
  change (selected.receivers.map Receiver.measuredClosing).sum -
    (((selected.donors.flatMap Donor.allocations).map Allocation.mass).sum +
      (selected.receivers.map Receiver.added).sum) = _
  rw [carried]
  ring

theorem Checked.local_residual_retained {selected received : Selection} (checked : Checked selected received)
    {receiver : Receiver} (member : receiver ∈ selected.receivers) :
    receiver.report (selected.donors.flatMap Donor.allocations) selected.tolerance ∈ received.report.receivers := by
  rw [checked.original, checked.valid.2.2.2]
  exact List.mem_map.mpr ⟨receiver, member, rfl⟩

#print axioms sum_registered_credits
#print axioms donor_stock_identity
#print axioms check_accepts
#print axioms Checked.receiver_residual_identity
#print axioms Checked.local_residual_retained

end GeoLean.RiverFormation.R04.RemappedStock
