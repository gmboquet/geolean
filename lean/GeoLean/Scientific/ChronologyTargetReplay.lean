import GeoLean.Statistics.E2EChronologyObservations

/-! The original chronology context retains the same rows and real support
in its detailed and published target views. -/
namespace GeoLean.Scientific.ChronologyTargetReplay

open GeoLean.Statistics.E2EChronologyObservations EpochFrame
open GeoLean.Wire

/-- Relate the two views to the same admitted original context document. -/
theorem replayOriginalCoordinates_projection_and_support
    {roster : Roster} {bytes : List UInt8} {limits : Limits} {dates : List AcceptedDate}
    (accepted : replayOriginalCoordinates roster bytes limits = some dates) :
    ∃ context, Grammar.ByteDocument bytes context ∧ Grammar.Admissible limits bytes context ∧
      replayCoordinates context roster = some dates ∧
      replay context roster = some (dates.map AcceptedDate.identityProjection) ∧
      dates.map AcceptedDate.original = roster.rows ∧
      ∀ date ∈ dates, date.coordinates.bp = originalTarget date.original ∧
        date.coordinates.ce.realSupport = date.coordinates.bp.realSupport ∧
        date.coordinates.kiloyear.realSupport = date.coordinates.bp.realSupport ∧
        date.coordinates.roundtrip.realSupport = date.coordinates.bp.realSupport := by
  obtain ⟨⟨context, grammar, admissible, retained⟩, ordered, supports⟩ :=
    replayOriginalCoordinates_support accepted
  refine ⟨context, grammar, admissible, retained, ?_, ordered, supports⟩
  simpa only [retained, Option.map_some] using (replayCoordinates_projection context roster).symm

#print axioms replayOriginalCoordinates_projection_and_support

end GeoLean.Scientific.ChronologyTargetReplay
