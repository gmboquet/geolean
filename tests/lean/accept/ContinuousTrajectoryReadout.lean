import GeoLean.Statistics.E2ETrajectoryReadout

/-! Unequal macrosteps with a mode inside the first stage. The checked final
output enclosure exceeds the declared usefulness tolerance. -/
namespace ContinuousTrajectoryReadoutFixture

open Set MeasureTheory
open GeoLean.Dynamics.ForcedMultirateHistory
open GeoLean.Statistics.E2EAffineLikelihood (Line Mode)
open GeoLean.Statistics.E2EJointFittedModes (curveErrorBand)
open GeoLean.Statistics.E2ETrajectoryReadout
open GeoLean.UQ.CalibratedPosteriorBounds (MassBound)

private def model : Model := ⟨⟨0,0,1⟩, ⟨0,0,0⟩, (⟨-2,-2⟩,⟨2,2⟩)⟩
private def first : Stage × Forcing := (⟨0,1/2,2,1/2,[0,0,0],0,0⟩, ⟨1/2,0,2⟩)
private def second : Stage × Forcing := (⟨1/2,3/2,1,3/2,[0,0],0,0⟩, ⟨1,0,2⟩)

private def history : History :=
  ⟨model, 2, 2, 1, 1/10, ⟨0,⟨0,0⟩,1,0,0⟩, true,
    [first,second], [0,3/2], (⟨1,0,0⟩,⟨0,1,0⟩)⟩

private def line : Line := ⟨1,0,1⟩
private def mode : Mode := ⟨"interior",1/4,3/8⟩

theorem retained_bound : history.checkEnclosure.map Result.maxRadius = some (3/2) := by decide +kernel
theorem tolerance_refused : history.check.map Result.maxRadius = none := by decide +kernel

private theorem chainPresent : history.chain.isSome := by decide +kernel
private def trace := history.chain.get chainPresent
private theorem terminalPresent : trace.getLast?.isSome := by decide +kernel
private def terminal := trace.getLast?.get terminalPresent

theorem mode_ignores_later_error : modeRadius history.maps.1 line mode trace = 1/2 := by decide +kernel

private def solution (t : ℝ) : RealPoint := (t,0)

private theorem laws (entry : Stage × Forcing) (member : entry ∈ history.stages) :
    FollowsStage history.model history.slowForcing entry.1 entry.2 solution (fun _ => 1) := by
  refine ⟨(continuous_id.prodMk continuous_const).continuousOn, ?_, ?_⟩
  · intro t _
    have derivative : HasDerivAt solution (1,0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t 0)
    convert derivative.hasDerivWithinAt using 1
    norm_num [history, model, AffineSegment.realAt, Model.forcedField, Model.field,
      Model.nominalOffset, Rate.evalReal, solution]
  · intro t _
    simp only [history, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> norm_num [first, second]

theorem interior_integral :
    MassBound (0,13/128)
      (∫ t in (mode.lower : ℝ)..(mode.upper : ℝ), readoutDensity history.maps.1 line solution t) := by
  have valid := (mode_readout_sound history line mode solution
    (Option.eq_some_of_isSome chainPresent) (Option.eq_some_of_isSome terminalPresent)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by norm_num [history, Point.real, solution]) laws
    (by
      intro t within
      simpa [mode, history, line, readoutDensity, OutputMap.atReal, Rate.evalReal, solution]
        using (show (0 : ℝ) ≤ t from (by norm_num [mode] : (0 : ℝ) ≤ (mode.lower : ℝ)).trans within.1))).2
  change MassBound (curveErrorBand line mode (modeRadius history.maps.1 line mode trace)) _ at valid
  rw [mode_ignores_later_error] at valid
  have band : curveErrorBand line mode (1/2) = (0,13/128) := by decide +kernel
  exact band ▸ valid

#print axioms retained_bound
#print axioms tolerance_refused
#print axioms mode_ignores_later_error
#print axioms interior_integral

end ContinuousTrajectoryReadoutFixture
