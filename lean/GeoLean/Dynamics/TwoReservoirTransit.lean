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

#print axioms Stocks.debit_exact
#print axioms Stocks.credit_exact
#print axioms Inventory.launch_conserves
#print axioms Inventory.deliver_conserves

end GeoLean.Dynamics.TwoReservoirTransit
