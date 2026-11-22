import GeoLean.Dynamics.TwoReservoirTransit

namespace GeoLean.TwoReservoirTransitFixture

open GeoLean.Dynamics.TwoReservoirTransit
open GeoLean.General (SourceIndex)

private def forwardRoute : SourceIndex := ⟨"source-to-reservoir", 19⟩
private def reverseRoute : SourceIndex := ⟨"reservoir-to-source", 19⟩
private def model : Model := ⟨⟨"selected-linked-clock", 21⟩, ⟨forwardRoute, 3⟩, ⟨reverseRoute, 1⟩⟩

private def outward : Pulse :=
  ⟨⟨"original-outward", 16⟩, forwardRoute, .toReservoir, 1, 4, 5⟩
private def earlyReturn : Pulse :=
  ⟨⟨"original-return-1", 17⟩, reverseRoute, .toSource, 2, 3, 2⟩
private def stockReturn : Pulse :=
  ⟨⟨"original-return-2", 17⟩, reverseRoute, .toSource, 5, 6, 6⟩
private def future : Pulse :=
  ⟨⟨"original-future", 15⟩, forwardRoute, .toReservoir, 9, 12, 3⟩

private def selected : Selection := ⟨model, ⟨"original-opening", 16⟩, ⟨"selected-pulse-roster", 21⟩,
  0, 10, ⟨12, 4⟩,
  [.dispatch outward, .dispatch earlyReturn, .receipt earlyReturn, .receipt outward,
   .dispatch stockReturn, .receipt stockReturn, .dispatch future]⟩
private def report : ClosingReport := ⟨10, ⟨12, 1⟩, [future],
  [future.original, stockReturn.original, earlyReturn.original, outward.original], 3, 16⟩
private def limit : Nat := 7

theorem complete_bidirectional_original_report_accepted :
    (CheckedLedger.check selected selected limit report).toOption.isSome = true := by
  decide +kernel

private def verified : CheckedLedger selected selected limit report :=
  (CheckedLedger.check selected selected limit report).toOption.get
    complete_bidirectional_original_report_accepted

private def reservoirAfter (eventCount : Nat) : Option ℚ :=
  (checkHistory model (Inventory.opening selected.start selected.initial)
    (selected.events.take eventCount)).toOption.map (fun result => result.1.stocks.reservoir)

theorem forward_arrival_funds_the_later_larger_return :
    reservoirAfter 3 = some 2 ∧ reservoirAfter 4 = some 7 ∧ reservoirAfter 5 = some 1 := by
  decide +kernel

theorem report_mass_conserved_with_future_cargo :
    report.total = selected.initial.total ∧ report.stocks.total = 13 ∧ report.inFlight = 3 :=
  ⟨verified.verifies_stock_and_custody.2.1, by decide +kernel, rfl⟩

theorem report_future_pulse_retains_exact_dispatch_and_due_date :
    selected.finish < future.arrival ∧ future.original ∈ report.dispatched ∧ 0 ≤ future.amount :=
  verified.verifies_stock_and_custody.2.2.2.2.2 future (by decide +kernel)

private def reason (expected submitted : Selection) (maximum : Nat) (values : ClosingReport) :
    Option Failure :=
  match CheckedLedger.check expected submitted maximum values with
  | .error failure => some failure
  | .ok _ => none

private def withEvents (events : List Event) : Option Failure :=
  let request := {selected with events}
  reason request request limit report

#guard reason selected {selected with openingSource := ⟨"foreign-opening", 15⟩} limit report ==
  some .originalsMismatch
#guard withEvents [.dispatch {outward with route := reverseRoute}] == some .pulseNotAdmitted
#guard withEvents [.dispatch {outward with arrival := 3}] == some .pulseNotAdmitted
#guard withEvents [.dispatch outward, .dispatch {earlyReturn with dispatch := 0, arrival := 1}] ==
  some .backwardsClock
#guard withEvents (selected.events.take 3 ++ [.receipt {outward with amount := 4}]) ==
  some .unmatchedReceipt
#guard withEvents [.dispatch outward, .dispatch earlyReturn, .receipt outward] ==
  some .overdueReceipt
#guard withEvents (selected.events.take 3 ++ [.dispatch {stockReturn with dispatch := 7 / 2, arrival := 9 / 2}]) ==
  some .insufficientStock
#guard withEvents (selected.events.take 6 ++ [.dispatch {future with original := outward.original}]) ==
  some .duplicateDispatch
#guard (let early := {selected with finish := 8}
  reason early early limit {report with time := 8}) == some .eventAfterClosing
#guard (let exactlyDue := {selected with finish := 12}
  reason exactlyDue exactlyDue limit {report with time := 12}) == some .unsettledAtOrBeforeClosing
#guard reason selected selected 6 report == some .openingOrHorizonRejected
#guard reason selected selected limit {report with outstanding := []} == some .reportMismatch

#print axioms complete_bidirectional_original_report_accepted
#print axioms forward_arrival_funds_the_later_larger_return
#print axioms report_mass_conserved_with_future_cargo
#print axioms report_future_pulse_retains_exact_dispatch_and_due_date

end GeoLean.TwoReservoirTransitFixture
