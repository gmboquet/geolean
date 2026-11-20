import ArchivedHistorySyntax
import GeoLean.Dynamics.ForcedMultirateContinuous

/-! The archived trajectory is enclosed under its declared forcing and ODE.
The large exact rational replay is checked in one kernel reduction. -/
namespace ArchivedForcedHistory
open GeoLean.Dynamics.ForcedMultirateHistory

set_option maxRecDepth 100000
set_option maxHeartbeats 160000000

def summary (original : OriginalHistory) (result : Result) :
    ℕ × ℕ × ℕ × ℚ × Bool × Bool :=
  (original.history.stages.length, result.trajectory.length, result.rows.length,
    original.history.tolerance,
    decide (original.history.tolerance < result.maxRadius ∧ result.maxRadius ≤ 6),
    result.useful original.history.tolerance)

def checked : Option (ℕ × ℕ × ℕ × ℚ × Bool × Bool) := do
  let original ← decodeOriginalHistory 4096 16384 archivedHistoryValue
  let result ← original.replayEnclosure
  return summary original result

theorem exact_replay : checked = some (32,33,4,1/10,true,false) := by decide +kernel

theorem original_enclosure :
    GeoLean.Wire.Grammar.ByteDocument archivedHistoryBytes archivedHistoryValue ∧
    ∃ original result, decodeOriginalHistory 4096 16384 archivedHistoryValue = some original ∧
      original.replayEnclosure = some result ∧ original.history.stages.length = 32 ∧
      result.trajectory.length = 33 ∧ result.rows.length = 4 ∧
      original.history.tolerance = 1/10 ∧
      (original.history.tolerance < result.maxRadius ∧ result.maxRadius ≤ 6) ∧
      original.replay = none ∧ original.history.ContinuousEnclosure result := by
  have evaluated := exact_replay
  unfold checked at evaluated
  obtain ⟨original,decoded,remaining⟩ := Option.bind_eq_some_iff.mp evaluated
  obtain ⟨result,replayed,verified⟩ := Option.bind_eq_some_iff.mp remaining
  have fields := Option.some.inj verified
  simp only [summary, Prod.mk.injEq] at fields
  obtain ⟨stages,points,outputs,tolerance,wide,refused⟩ := fields
  have eligible : original.replay = none := by
    rw [OriginalHistory.replay, replayed]
    simp [refused]
  exact ⟨archivedHistoryValid,original,result,decoded,replayed,stages,points,outputs,tolerance,
    of_decide_eq_true wide,eligible,
    History.checked_enclosure_sound (OriginalHistory.replayEnclosure_checked replayed)⟩

#print axioms exact_replay
#print axioms original_enclosure

end ArchivedForcedHistory
