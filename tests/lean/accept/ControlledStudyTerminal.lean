import GeoLean.Proof.ControlledStudyTerminal

namespace GeoLean.ControlledStudyTerminalFixture

open GeoLean.Dynamics.ForcedMultirateHistory
open GeoLean.Proof.ControlledStudyTerminal
open GeoLean.Statistics.SharedHistoryCoverage (Band)

private def endpoint : State := ⟨3/4, ⟨1/2, 1/4⟩, 1, 1/32, 1/32⟩

private def rows : Rows :=
  [("gradual", (7/16, 9/16), (3/16, 5/16)), ("pulsed", (0, 1), (0, 1))]

def refusal {α : Type} (checked : Except Refusal α) : Option Refusal :=
  match checked with
  | .ok _ => none
  | .error reason => some reason

theorem uses_full_terminal_radius : refusal (checkRow endpoint (3/4) "gradual" rows) = none :=
  by decide +kernel

theorem numerical_radius_alone_insufficient :
    refusal (checkRow endpoint (3/4) "gradual" [("gradual", (15/32, 17/32), (3/16, 5/16))]) =
      some .containment := by decide +kernel

theorem disjoint_terminal_refused :
    refusal (checkRow endpoint (3/4) "gradual" [("gradual", (3/4, 1), (3/16, 5/16))]) =
      some .disjoint := by decide +kernel

theorem changed_terminal_time_refused : refusal (checkRow endpoint 1 "gradual" rows) = some .horizon :=
  by decide +kernel

theorem duplicate_history_row_refused : refusal (checkRow endpoint (3/4) "gradual" (rows ++ rows)) = some .row :=
  by decide +kernel

theorem absent_history_row_refused : refusal (checkRow endpoint (3/4) "unknown" rows) = some .row :=
  by decide +kernel

theorem both_endpoint_coordinates {trace : ℝ → RealPoint}
    (checked : BoundRow endpoint (3/4) "gradual" rows)
    (enclosure : dist endpoint.value.real (trace (endpoint.time : ℝ)) ≤ (endpoint.totalError : ℝ)) :
    (⟨7/16, 9/16⟩ : Band).Contains (trace (3/4)).1 ∧
    (⟨3/16, 5/16⟩ : Band).Contains (trace (3/4)).2 := by
  have found := checked.encloses enclosure (slow := (7/16, 9/16)) (fast := (3/16, 5/16)) (by simp [rows])
  simpa using found

#print axioms uses_full_terminal_radius
#print axioms numerical_radius_alone_insufficient
#print axioms disjoint_terminal_refused
#print axioms changed_terminal_time_refused
#print axioms duplicate_history_row_refused
#print axioms absent_history_row_refused
#print axioms both_endpoint_coordinates

end GeoLean.ControlledStudyTerminalFixture
