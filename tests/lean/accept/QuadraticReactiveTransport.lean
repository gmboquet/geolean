import GeoLean.Dynamics.QuadraticReactiveTransport

namespace GeoLean.QuadraticReactiveTransportFixture

open GeoLean.Dynamics.QuadraticReactiveTransport
open GeoLean.FEM
open GeoLean.General (SourceIndex)
open scoped BigOperators

private def transport : FiniteVolumeTransport.Selection :=
  ⟨⟨"periodic-transport", 18⟩, ⟨"two-unit-cells", 14⟩, ⟨"one-unit-clock", 14⟩,
    ⟨"original-mobile-field", 21⟩, ⟨1, 0, 1, 1 / 2⟩, [20, 0], [1, 0]⟩

private def gridReport : FiniteVolumeTransport.Report :=
  ⟨[10, 10], [10, 0], [true, false], [true, true]⟩

private def firstWet : Reaction := ⟨0, 1 / 2, 1, 18⟩
private def secondWet : Reaction := ⟨1 / 2, 1, 2, 16⟩
private def firstDry : Reaction := ⟨0, 1 / 2, 1, 4⟩
private def secondDry : Reaction := ⟨1 / 2, 1, 1, 2⟩
private def reset : VolumeReset := ⟨⟨"wet-volume-boundary", 19⟩, 1 / 2, 1, 2⟩

private def wetStart : State ℚ := ⟨10, 0, 10⟩
private def wetMiddle : State ℚ := ⟨1, 9, 1⟩
private def wetReprepared : State ℚ := ⟨1, 9, 1 / 2⟩
private def wetTerminal : State ℚ := ⟨9 / 16, 151 / 16, 9 / 32⟩
private def dryStart : State ℚ := ⟨10, 2, 10⟩
private def dryMiddle : State ℚ := ⟨2, 10, 2⟩
private def dryTerminal : State ℚ := ⟨1, 11, 1⟩

private def wetFirstKey : SourceIndex := ⟨"wet-{0,1/2}", 11⟩
private def wetSecondKey : SourceIndex := ⟨"wet-{1/2,1}", 11⟩
private def dryFirstKey : SourceIndex := ⟨"dry-{0,1/2}", 11⟩
private def drySecondKey : SourceIndex := ⟨"dry-{1/2,1}", 11⟩
private def wetCellKey : SourceIndex := ⟨"wet-grid-slot-0", 15⟩
private def dryCellKey : SourceIndex := ⟨"dry-grid-slot-1", 15⟩

private def wetCell : CellSelection := ⟨wetCellKey, 1, 0, 2,
  [⟨wetFirstKey, firstWet, none, 0⟩, ⟨wetSecondKey, secondWet, some reset, 25 / 128⟩]⟩
private def dryCell : CellSelection := ⟨dryCellKey, 1, 2, 2,
  [⟨dryFirstKey, firstDry, none, 0⟩, ⟨drySecondKey, secondDry, none, 0⟩]⟩

private def observedWetFirst : SubstepObservation := ⟨wetFirstKey, firstWet, none, wetStart, wetMiddle⟩
private def observedWetSecond : SubstepObservation :=
  ⟨wetSecondKey, secondWet, some reset, wetReprepared, wetTerminal⟩
private def observedWet : CellObservations := ⟨wetCellKey, wetStart, [observedWetFirst, observedWetSecond]⟩
private def observedDry : CellObservations := ⟨dryCellKey, dryStart,
  [⟨dryFirstKey, firstDry, none, dryStart, dryMiddle⟩,
   ⟨drySecondKey, secondDry, none, dryMiddle, dryTerminal⟩]⟩

private def selected : SplitSelection := ⟨transport, 2, ![wetCell, dryCell]⟩
private def original : SplitOriginal selected := ⟨transport, gridReport,
  ![observedWet, observedDry], ![wetTerminal, dryTerminal]⟩

#guard (CheckedSplit.check selected original).toOption.isSome

theorem reported_grid_mass_is_twenty_two (replayed : CheckedSplit selected original) :
    (∑ cell, (original.terminal cell).total) = 22 := by
  rw [replayed.grid_mass_conserved]
  decide +kernel

theorem actual_wet_substep_keeps_its_stiff_residual :
    firstWet.coefficient = 9 ∧ secondWet.residual wetReprepared.mobile wetTerminal.mobile = 25 / 128 ∧
    wetMiddle.total = wetReprepared.total ∧ wetReprepared.concentration = 1 / 2 := by
  decide +kernel

private noncomputable def exactWet : State ℝ := ⟨1 / 2, 19 / 2, 1 / 4⟩

theorem independently_solved_wet_real_reference :
    RealReactionPath wetStart.real wetCell.schedule exactWet := by
  let middle : State ℝ := ⟨1, 9, 1⟩
  have first : firstWet.Equations wetStart.real.mobile wetStart.real.product middle := by
    constructor <;> norm_num [firstWet, wetStart, State.real, middle, State.total, Reaction.balance,
      Reaction.coefficient]
  have second : secondWet.Equations middle.mobile middle.product exactWet := by
    constructor <;> norm_num [secondWet, middle, exactWet, State.total, Reaction.balance,
      Reaction.coefficient]
  exact .cons first (.cons second (.nil _))

theorem rational_bounds_cover_nonzero_wet_concentration_error :
    (wetCell.schedule.foldl Radius.advance Radius.zero) = ⟨25 / 128, 25 / 128, 25 / 256⟩ ∧
    |(wetTerminal.concentration : ℝ) - exactWet.concentration| = 1 / 32 := by
  refine ⟨by decide +kernel, ?_⟩
  norm_num [wetTerminal, exactWet]

private def failureCode (demand : SplitSelection) (observation : SplitOriginal demand) : Option SplitFailure :=
  match CheckedSplit.check demand observation with
  | .error failure => some failure
  | .ok _ => none

private def wetFailure (demand : CellSelection) (observation : CellObservations) : Option SplitFailure :=
  let grid : SplitSelection := {selected with cells := ![demand, dryCell]}
  failureCode grid ⟨transport, gridReport, ![observation, observedDry], ![wetTerminal, dryTerminal]⟩

private def withSecondObservation (second : SubstepObservation) : CellObservations :=
  {observedWet with stages := [observedWetFirst, second]}

private def withSecondReset (event : Option VolumeReset) : CellSelection :=
  {wetCell with schedule := [⟨wetFirstKey, firstWet, none, 0⟩,
    ⟨wetSecondKey, secondWet, event, 25 / 128⟩]}

#guard failureCode selected {original with transportReport := {gridReport with values := [20, 0]}} ==
  some .transportReportMismatch
#guard wetFailure wetCell {observedWet with postTransport := wetMiddle} ==
  some (.cellRejected 0 .initialAfterTransportMismatch)
#guard wetFailure wetCell (withSecondObservation {observedWetSecond with prepared := wetMiddle}) ==
  some (.cellRejected 0 .boundaryRejected)
#guard wetFailure (withSecondReset none) (withSecondObservation {observedWetSecond with reset := none}) ==
  some (.cellRejected 0 .boundaryRejected)
#guard (let shifted := {reset with time := 3 / 4}
  wetFailure (withSecondReset (some shifted))
    (withSecondObservation {observedWetSecond with reset := some shifted})) ==
  some (.cellRejected 0 .boundaryRejected)
#guard wetFailure wetCell (withSecondObservation {observedWetSecond with reaction := {secondWet with rate := 15}}) ==
  some (.cellRejected 0 .foreignSubstep)
#guard wetFailure wetCell {observedWet with stages := [observedWetFirst]} ==
  some (.cellRejected 0 .sequenceMismatch)
#guard wetFailure {wetCell with maximumSubsteps := 1} observedWet ==
  some (.cellRejected 0 .unapprovedHorizon)
#guard wetFailure {wetCell with schedule := [⟨wetFirstKey, firstWet, none, 0⟩,
    ⟨wetSecondKey, secondWet, some reset, 1 / 10⟩]} observedWet ==
  some (.cellRejected 0 .reactionRejected)
#guard failureCode selected {original with terminal := ![⟨1 / 2, 19 / 2, 1 / 4⟩, dryTerminal]} ==
  some (.terminalMismatch 0)

#print axioms reported_grid_mass_is_twenty_two
#print axioms actual_wet_substep_keeps_its_stiff_residual
#print axioms independently_solved_wet_real_reference
#print axioms rational_bounds_cover_nonzero_wet_concentration_error

end GeoLean.QuadraticReactiveTransportFixture
