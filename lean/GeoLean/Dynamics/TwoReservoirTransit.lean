import GeoLean.General.ScientificTypes
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Exact bidirectional pulse exchange with explicitly unsettled stock. -/
namespace GeoLean.Dynamics.TwoReservoirTransit

open GeoLean.General (SourceIndex)

inductive Direction where
  | toReservoir
  | toSource
  deriving DecidableEq, Repr

structure Stocks where
  source : ℚ
  reservoir : ℚ
  deriving DecidableEq

def Stocks.total (stocks : Stocks) : ℚ := stocks.source + stocks.reservoir

def Stocks.debit (stocks : Stocks) (direction : Direction) (amount : ℚ) : Stocks :=
  match direction with
  | .toReservoir => {stocks with source := stocks.source - amount}
  | .toSource => {stocks with reservoir := stocks.reservoir - amount}

def Stocks.credit (stocks : Stocks) (direction : Direction) (amount : ℚ) : Stocks :=
  match direction with
  | .toReservoir => {stocks with reservoir := stocks.reservoir + amount}
  | .toSource => {stocks with source := stocks.source + amount}

theorem Stocks.debit_exact (stocks : Stocks) (direction : Direction) (amount : ℚ) :
    (stocks.debit direction amount).total = stocks.total - amount := by
  cases direction <;> simp only [Stocks.debit, Stocks.total] <;> ring

theorem Stocks.credit_exact (stocks : Stocks) (direction : Direction) (amount : ℚ) :
    (stocks.credit direction amount).total = stocks.total + amount := by
  cases direction <;> simp only [Stocks.credit, Stocks.total] <;> ring

structure Pulse where
  original : SourceIndex
  route : SourceIndex
  direction : Direction
  dispatch : ℚ
  arrival : ℚ
  amount : ℚ
  deriving DecidableEq

structure Inventory where
  time : ℚ
  stocks : Stocks
  unsettled : List Pulse
  dispatched : List SourceIndex
  deriving DecidableEq

def Inventory.inFlight (inventory : Inventory) : ℚ :=
  (inventory.unsettled.map Pulse.amount).sum

def Inventory.total (inventory : Inventory) : ℚ := inventory.stocks.total + inventory.inFlight

def Inventory.launch (inventory : Inventory) (pulse : Pulse) : Inventory :=
  ⟨pulse.dispatch, inventory.stocks.debit pulse.direction pulse.amount,
    pulse :: inventory.unsettled, pulse.original :: inventory.dispatched⟩

def Inventory.deliver (inventory : Inventory) (pulse : Pulse) : Inventory :=
  ⟨pulse.arrival, inventory.stocks.credit pulse.direction pulse.amount,
    inventory.unsettled.erase pulse, inventory.dispatched⟩

theorem Inventory.launch_conserves (inventory : Inventory) (pulse : Pulse) :
    (inventory.launch pulse).total = inventory.total := by
  simp only [Inventory.total, Inventory.inFlight, Inventory.launch, Stocks.debit_exact, List.map_cons, List.sum_cons]
  ring

/-- Matching one outstanding pulse transfers its actual mass out of transit. -/
theorem Inventory.deliver_conserves (inventory : Inventory) (pulse : Pulse)
    (outstanding : pulse ∈ inventory.unsettled) :
    (inventory.deliver pulse).total = inventory.total := by
  have removed := ((List.perm_cons_erase outstanding).map Pulse.amount).sum_eq
  simp only [List.map_cons, List.sum_cons] at removed
  simp only [Inventory.total, Inventory.inFlight, Inventory.deliver, Stocks.credit_exact]
  linarith

structure Route where
  original : SourceIndex
  lag : ℚ
  deriving DecidableEq

structure Model where
  clock : SourceIndex
  forward : Route
  reverse : Route
  deriving DecidableEq

def Model.route (model : Model) : Direction → Route
  | .toReservoir => model.forward
  | .toSource => model.reverse

def Pulse.Valid (pulse : Pulse) (model : Model) : Prop :=
  pulse.route = (model.route pulse.direction).original ∧ 0 ≤ pulse.amount ∧
    0 < (model.route pulse.direction).lag ∧ pulse.arrival = pulse.dispatch + (model.route pulse.direction).lag

instance (pulse : Pulse) (model : Model) : Decidable (pulse.Valid model) := by
  unfold Pulse.Valid
  infer_instance

theorem Pulse.arrival_after_dispatch {pulse : Pulse} {model : Model} (valid : pulse.Valid model) :
    pulse.dispatch < pulse.arrival := by
  rw [valid.2.2.2]
  exact lt_add_of_pos_right _ valid.2.2.1

def Stocks.available (stocks : Stocks) : Direction → ℚ
  | .toReservoir => stocks.source
  | .toSource => stocks.reservoir

def Stocks.Nonnegative (stocks : Stocks) : Prop := 0 ≤ stocks.source ∧ 0 ≤ stocks.reservoir

theorem Stocks.debit_nonnegative {stocks : Stocks} (valid : stocks.Nonnegative) (direction : Direction)
    {amount : ℚ} (available : amount ≤ stocks.available direction) :
    (stocks.debit direction amount).Nonnegative := by
  cases direction
  · exact ⟨sub_nonneg.mpr available, valid.2⟩
  · exact ⟨valid.1, sub_nonneg.mpr available⟩

theorem Stocks.credit_nonnegative {stocks : Stocks} (valid : stocks.Nonnegative) (direction : Direction)
    {amount : ℚ} (nonnegative : 0 ≤ amount) : (stocks.credit direction amount).Nonnegative := by
  cases direction
  · exact ⟨valid.1, add_nonneg valid.2 nonnegative⟩
  · exact ⟨add_nonneg valid.1 nonnegative, valid.2⟩

/-- At an event time no previously due delivery can be skipped. Events at the
same selected clock coordinate can be processed in their declared order. -/
def Inventory.NoOverdueAt (inventory : Inventory) (time : ℚ) : Prop :=
  ∀ pulse ∈ inventory.unsettled, time ≤ pulse.arrival

instance (inventory : Inventory) (time : ℚ) : Decidable (inventory.NoOverdueAt time) := by
  unfold Inventory.NoOverdueAt
  infer_instance

def Inventory.Nonnegative (inventory : Inventory) : Prop :=
  inventory.stocks.Nonnegative ∧ ∀ pulse ∈ inventory.unsettled, 0 ≤ pulse.amount

inductive Event where
  | dispatch (pulse : Pulse)
  | receipt (pulse : Pulse)
  deriving DecidableEq

def Event.pulse : Event → Pulse
  | .dispatch pulse | .receipt pulse => pulse

def Event.time : Event → ℚ
  | .dispatch pulse => pulse.dispatch
  | .receipt pulse => pulse.arrival

def Event.effect (event : Event) (inventory : Inventory) : Inventory :=
  match event with
  | .dispatch pulse => inventory.launch pulse
  | .receipt pulse => inventory.deliver pulse

def Event.ActionValid (event : Event) (inventory : Inventory) : Prop :=
  match event with
  | .dispatch pulse => pulse.original ∉ inventory.dispatched ∧
    pulse.amount ≤ inventory.stocks.available pulse.direction
  | .receipt pulse => pulse ∈ inventory.unsettled

instance (event : Event) (inventory : Inventory) : Decidable (event.ActionValid inventory) := by
  cases event <;> unfold Event.ActionValid <;> infer_instance

def Event.Valid (event : Event) (model : Model) (inventory : Inventory) : Prop :=
  event.pulse.Valid model ∧ inventory.time ≤ event.time ∧ inventory.NoOverdueAt event.time ∧
    event.ActionValid inventory

theorem Event.conserves {event : Event} {model : Model} {inventory : Inventory}
    (admitted : event.Valid model inventory) : (event.effect inventory).total = inventory.total := by
  cases event with
  | dispatch pulse => exact inventory.launch_conserves pulse
  | receipt pulse => exact inventory.deliver_conserves pulse admitted.2.2.2

theorem Event.preserves_nonnegative {event : Event} {model : Model} {inventory : Inventory}
    (admitted : event.Valid model inventory) (valid : inventory.Nonnegative) :
    (event.effect inventory).Nonnegative := by
  have amount := admitted.1.2.1
  cases event with
  | dispatch pulse =>
    refine ⟨Stocks.debit_nonnegative valid.1 pulse.direction admitted.2.2.2.2, fun packet member => ?_⟩
    rcases List.mem_cons.mp member with rfl | carried
    · exact amount
    · exact valid.2 packet carried
  | receipt pulse =>
    exact ⟨Stocks.credit_nonnegative valid.1 pulse.direction amount,
      fun original member => valid.2 original (List.mem_of_mem_erase member)⟩

inductive Failure where
  | pulseNotAdmitted
  | backwardsClock
  | overdueReceipt
  | duplicateDispatch
  | insufficientStock
  | unmatchedReceipt
  | originalsMismatch
  | openingOrHorizonRejected
  | eventAfterClosing
  | unsettledAtOrBeforeClosing
  | reportMismatch
  deriving DecidableEq, Repr

structure CheckedEvent (model : Model) (inventory : Inventory) (event : Event) : Type where
  admitted : event.Valid model inventory

private def Event.actionFailure (event : Event) (inventory : Inventory) : Failure :=
  match event with
  | .dispatch pulse =>
    if pulse.original ∈ inventory.dispatched then .duplicateDispatch else .insufficientStock
  | .receipt _ => .unmatchedReceipt

def CheckedEvent.check (model : Model) (inventory : Inventory) (event : Event) :
    Except Failure (CheckedEvent model inventory event) :=
  if pulse : event.pulse.Valid model then
    if clock : inventory.time ≤ event.time then
      if due : inventory.NoOverdueAt event.time then
        if action : event.ActionValid inventory then .ok ⟨pulse, clock, due, action⟩
        else .error (event.actionFailure inventory)
      else .error .overdueReceipt
    else .error .backwardsClock
  else .error .pulseNotAdmitted

structure Inventory.Lineage (inventory : Inventory) : Prop where
  unique_dispatches : inventory.dispatched.Nodup
  unique_pending : (inventory.unsettled.map Pulse.original).Nodup
  pending_dispatched : ∀ pulse ∈ inventory.unsettled, pulse.original ∈ inventory.dispatched

theorem CheckedEvent.retains_lineage {model inventory event}
    (checked : CheckedEvent model inventory event) (original : inventory.Lineage) :
    (event.effect inventory).Lineage := by
  cases event with
  | dispatch pulse =>
    have fresh : pulse.original ∉ inventory.dispatched := checked.admitted.2.2.2.1
    have pending_fresh : pulse.original ∉ inventory.unsettled.map Pulse.original := by
      intro claimed
      obtain ⟨other, pending, exactKey⟩ := List.mem_map.mp claimed
      exact fresh (exactKey ▸ original.pending_dispatched other pending)
    refine ⟨List.nodup_cons.mpr ⟨fresh, original.unique_dispatches⟩,
      List.nodup_cons.mpr ⟨pending_fresh, original.unique_pending⟩, fun other pending => ?_⟩
    rcases List.mem_cons.mp pending with rfl | carried
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (original.pending_dispatched other carried)
  | receipt pulse =>
    refine ⟨original.unique_dispatches, (List.erase_sublist.map Pulse.original).nodup original.unique_pending,
      fun other pending => original.pending_dispatched other (List.mem_of_mem_erase pending)⟩

theorem CheckedEvent.receipt_consumes_identity {model inventory pulse}
    (checked : CheckedEvent model inventory (.receipt pulse)) (original : inventory.Lineage) :
    pulse.original ∉ (inventory.deliver pulse).unsettled.map Pulse.original := by
  have permutation := (List.perm_cons_erase checked.admitted.2.2.2).map Pulse.original
  have unique : (pulse.original :: (inventory.deliver pulse).unsettled.map Pulse.original).Nodup :=
    permutation.nodup_iff.mp original.unique_pending
  exact (List.nodup_cons.mp unique).1

theorem Event.retains_dispatch (event : Event) {inventory : Inventory} {key : SourceIndex}
    (seen : key ∈ inventory.dispatched) : key ∈ (event.effect inventory).dispatched := by
  cases event with
  | dispatch pulse => exact List.mem_cons_of_mem pulse.original seen
  | receipt _ => exact seen

theorem CheckedEvent.preserves_due {model inventory event} (checked : CheckedEvent model inventory event) :
    (event.effect inventory).NoOverdueAt (event.effect inventory).time := by
  cases event with
  | dispatch pulse =>
    intro other member
    rcases List.mem_cons.mp member with rfl | carried
    · exact (Pulse.arrival_after_dispatch checked.admitted.1).le
    · exact checked.admitted.2.2.1 other carried
  | receipt pulse =>
    exact fun pending member => checked.admitted.2.2.1 pending (List.mem_of_mem_erase member)

theorem Event.effect_clock (event : Event) (inventory : Inventory) :
    (event.effect inventory).time = event.time := by cases event <;> rfl

structure Inventory.Valid (inventory : Inventory) : Prop where
  nonnegative : inventory.Nonnegative
  lineage : inventory.Lineage
  timely : inventory.NoOverdueAt inventory.time

def Inventory.opening (time : ℚ) (stocks : Stocks) : Inventory := ⟨time, stocks, [], []⟩

theorem Inventory.opening_valid (time : ℚ) {stocks : Stocks} (nonnegative : stocks.Nonnegative) :
    (Inventory.opening time stocks).Valid := by
  refine ⟨⟨nonnegative, by simp [Inventory.opening]⟩, ?_, ?_⟩
  · constructor <;> simp [Inventory.opening]
  · simp [Inventory.NoOverdueAt, Inventory.opening]

inductive CheckedHistory (model : Model) : Inventory → List Event → Inventory → Type
  | done (inventory : Inventory) : CheckedHistory model inventory [] inventory
  | step {inventory terminal : Inventory} {event : Event} {remaining : List Event}
      (head : CheckedEvent model inventory event)
      (tail : CheckedHistory model (event.effect inventory) remaining terminal) :
      CheckedHistory model inventory (event :: remaining) terminal

def checkHistory (model : Model) (inventory : Inventory) :
    (events : List Event) → Except Failure (Σ terminal, CheckedHistory model inventory events terminal)
  | [] => .ok ⟨inventory, .done inventory⟩
  | event :: remaining => do
    let first ← CheckedEvent.check model inventory event
    let ⟨terminal, rest⟩ ← checkHistory model (event.effect inventory) remaining
    return ⟨terminal, .step first rest⟩

theorem CheckedHistory.preserves {model opening events terminal}
    (history : CheckedHistory model opening events terminal) (valid : opening.Valid) :
    terminal.total = opening.total ∧ opening.time ≤ terminal.time ∧ terminal.Valid := by
  induction history with
  | done => exact ⟨rfl, le_rfl, valid⟩
  | @step inventory terminal event remaining first _ next =>
    have new : (event.effect inventory).Valid :=
      ⟨Event.preserves_nonnegative first.admitted valid.nonnegative,
        first.retains_lineage valid.lineage, first.preserves_due⟩
    obtain ⟨conserved, later, final⟩ := next new
    have monotone : inventory.time ≤ (event.effect inventory).time := by
      rw [Event.effect_clock]
      exact first.admitted.2.1
    exact ⟨conserved.trans (Event.conserves first.admitted), monotone.trans later, final⟩

theorem CheckedHistory.retains_dispatch {model opening events terminal}
    (history : CheckedHistory model opening events terminal) {key : SourceIndex}
    (seen : key ∈ opening.dispatched) : key ∈ terminal.dispatched := by
  induction history with
  | done => exact seen
  | @step _ _ event _ _ _ next => exact next (event.retains_dispatch seen)

structure Selection where
  model : Model
  openingSource : SourceIndex
  rosterSource : SourceIndex
  start : ℚ
  finish : ℚ
  initial : Stocks
  events : List Event
  deriving DecidableEq

def Selection.Valid (selected : Selection) (maximumEvents : Nat) : Prop :=
  selected.start < selected.finish ∧ selected.initial.Nonnegative ∧
    0 < selected.model.forward.lag ∧ 0 < selected.model.reverse.lag ∧
    selected.events.length ≤ maximumEvents

instance (selected : Selection) (maximumEvents : Nat) : Decidable (selected.Valid maximumEvents) := by
  unfold Selection.Valid Stocks.Nonnegative
  infer_instance

def Inventory.AllDueSettled (inventory : Inventory) (finish : ℚ) : Prop :=
  ∀ pulse ∈ inventory.unsettled, finish < pulse.arrival

instance (inventory : Inventory) (finish : ℚ) : Decidable (inventory.AllDueSettled finish) := by
  unfold Inventory.AllDueSettled
  infer_instance

structure ClosingReport where
  time : ℚ
  stocks : Stocks
  outstanding : List Pulse
  dispatched : List SourceIndex
  inFlight : ℚ
  total : ℚ
  deriving DecidableEq

def ClosingReport.ofInventory (inventory : Inventory) (finish : ℚ) : ClosingReport :=
  ⟨finish, inventory.stocks, inventory.unsettled, inventory.dispatched, inventory.inFlight, inventory.total⟩

structure CheckedLedger (selected submitted : Selection) (maximumEvents : Nat)
    (reported : ClosingReport) where
  originals : submitted = selected
  valid : selected.Valid maximumEvents
  terminal : Inventory
  history : CheckedHistory selected.model (Inventory.opening selected.start selected.initial)
    selected.events terminal
  closing : terminal.time ≤ selected.finish
  due : terminal.AllDueSettled selected.finish
  printed : reported = ClosingReport.ofInventory terminal selected.finish

/-- Settlement is inclusive at closing. A future shipment remains in flight
and an already due shipment must appear as its exact receipt. -/
def CheckedLedger.check (selected submitted : Selection) (maximumEvents : Nat)
    (reported : ClosingReport) : Except Failure (CheckedLedger selected submitted maximumEvents reported) :=
  if originals : submitted = selected then
    if valid : selected.Valid maximumEvents then
      match checkHistory selected.model (Inventory.opening selected.start selected.initial) selected.events with
      | .error failure => .error failure
      | .ok ⟨terminal, history⟩ =>
        if closing : terminal.time ≤ selected.finish then
          if due : terminal.AllDueSettled selected.finish then
            if printed : reported = ClosingReport.ofInventory terminal selected.finish then
              .ok ⟨originals, valid, terminal, history, closing, due, printed⟩
            else .error .reportMismatch
          else .error .unsettledAtOrBeforeClosing
        else .error .eventAfterClosing
    else .error .openingOrHorizonRejected
  else .error .originalsMismatch

theorem CheckedLedger.verifies_stock_and_custody {selected submitted maximumEvents reported}
    (ledger : CheckedLedger selected submitted maximumEvents reported) :
    reported.time = selected.finish ∧ reported.total = selected.initial.total ∧
    reported.stocks.Nonnegative ∧ (reported.outstanding.map Pulse.original).Nodup ∧
    reported.dispatched.Nodup ∧
    (∀ pulse ∈ reported.outstanding, selected.finish < pulse.arrival ∧
      pulse.original ∈ reported.dispatched ∧ 0 ≤ pulse.amount) := by
  obtain ⟨mass, _, certificate⟩ :=
    ledger.history.preserves (Inventory.opening_valid _ ledger.valid.2.1)
  rw [ledger.printed]
  refine ⟨rfl, ?_, certificate.nonnegative.1, certificate.lineage.unique_pending,
    certificate.lineage.unique_dispatches, fun pulse pending => ?_⟩
  · simpa only [ClosingReport.ofInventory, Inventory.total, Inventory.inFlight, Inventory.opening,
      List.map_nil, List.sum_nil, add_zero] using mass
  · exact ⟨ledger.due pulse pending, certificate.lineage.pending_dispatched pulse pending,
      certificate.nonnegative.2 pulse pending⟩

#print axioms Stocks.debit_exact
#print axioms Stocks.credit_exact
#print axioms Inventory.launch_conserves
#print axioms Inventory.deliver_conserves
#print axioms Pulse.arrival_after_dispatch
#print axioms Event.conserves
#print axioms Event.preserves_nonnegative
#print axioms CheckedEvent.retains_lineage
#print axioms CheckedEvent.receipt_consumes_identity
#print axioms Event.retains_dispatch
#print axioms CheckedEvent.preserves_due
#print axioms Inventory.opening_valid
#print axioms CheckedHistory.preserves
#print axioms CheckedHistory.retains_dispatch
#print axioms CheckedLedger.verifies_stock_and_custody

end GeoLean.Dynamics.TwoReservoirTransit
