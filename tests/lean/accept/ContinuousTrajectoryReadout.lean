import GeoLean.Statistics.E2ETrajectoryReadout
import GeoLean.Dynamics.RegisteredFEMPublication

/-! Unequal macrosteps with a mode inside the first stage. The checked final
output enclosure exceeds the declared usefulness tolerance. -/
namespace ContinuousTrajectoryReadoutFixture

open Set MeasureTheory
open GeoLean.Dynamics.ForcedMultirateHistory
open GeoLean.Dynamics.RegisteredFEMPublication (checkPublished)
open GeoLean.Wire (Value)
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

private def exactFields (fields : List (String × String)) : List (String × Value) :=
  fields.map fun (key, number) => (key, .string number)

private def reportStage (time lag error : String) : Value :=
  .object (exactFields [("end_time", time), ("exchange_lag", lag), ("forcing_lower", "0/1"),
    ("forcing_upper", "2/1"), ("forcing_radius", "1/1"), ("forcing_error", error),
    ("numerical_error", "0/1"), ("total_state_error", error)])

private def reportChannel (center lower upper radius : String) : Value :=
  .object (exactFields [("center", center), ("radius", radius),
    ("lower", lower), ("upper", upper)])

private def reportRow (t : String) (first second : Value) : Value :=
  .object (exactFields [("time", t)] ++ [("values", .array
    [first, second])])

private def historyIdentity : Value := .object [
  ("history_digest", .string "history"), ("producer_output", .object [("source_digest", .string "source")]),
  ("forcing_enclosure", .object [("source_digest", .string "forcing")])]

private def publication (firstError status : String) : Value :=
  let initial := reportChannel "0/1" "0/1" "0/1" "0/1"
  .object (exactFields [("final_time", "3/2"), ("growth_enclosure", "1/1"),
    ("numerical_trajectory_error", "0/1"), ("forcing_error", "3/2"), ("total_trajectory_error", "3/2"),
    ("output_tolerance", "1/10"), ("max_output_radius", "3/2")] ++ [
      ("scheme", .string "forced-two-component-affine-multirate-history/v1"),
      ("status", .string status), ("dynamics_status", .string "BOUND_VERIFIED"),
      ("source_digest", .string "source"), ("history_digest", .string "history"),
      ("forcing_source_digest", .string "forcing"), ("forcing_component", .string "slow"),
      ("unresolved", .array [.string "useful_output_tolerance"]),
      ("stage_bounds", .array [reportStage "1/2" "1/2" firstError, reportStage "3/2" "1/1" "3/2"]),
      ("output_bounds", .array [reportRow "0/1" initial initial,
        reportRow "3/2" (reportChannel "3/2" "0/1" "3/1" "3/2")
          (reportChannel "0/1" "-3/2" "3/2" "3/2")])])

private def check (firstError status : String) : Option Unit := do
  let (trace, result) ← history.checkTrace
  checkPublished 4096 historyIdentity history trace result (publication firstError status)

set_option maxHeartbeats 4000000 in
theorem published_open_checked : check "1/2" "OPEN" = some () := by decide +kernel
theorem stale_stage_refused : check "0/1" "OPEN" = none := by decide +kernel
theorem changed_disposition_refused : check "1/2" "BOUND_VERIFIED" = none := by decide +kernel

private theorem chainPresent : history.chain.isSome := by decide +kernel
private def trace := history.chain.get chainPresent
private theorem terminalPresent : trace.getLast?.isSome := by decide +kernel
private def terminal := trace.getLast?.get terminalPresent

theorem mode_ignores_later_error : modeRadius history.maps.1 line mode trace = 1/2 := by decide +kernel

theorem wide_mode_refuses_nonnegative :
    ¬ provesNonnegative line mode (modeRadius history.maps.1 line mode trace) := by
  rw [mode_ignores_later_error]
  decide +kernel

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
#print axioms published_open_checked
#print axioms stale_stage_refused
#print axioms changed_disposition_refused
#print axioms mode_ignores_later_error
#print axioms wide_mode_refuses_nonnegative
#print axioms interior_integral

end ContinuousTrajectoryReadoutFixture
