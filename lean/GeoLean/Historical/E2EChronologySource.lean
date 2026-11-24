import GeoLean.Statistics.E2EObservationReplay

/-! The date controls exported from a checked observation receipt retain the
original row order, temporal supports, and the declared shared age law. -/
namespace GeoLean.Historical.E2EChronologySource

open GeoLean.Wire
open GeoLean.Statistics.E2EChronologyObservations
open GeoLean.Statistics.E2EObservationReplay
open scoped BigOperators

structure DatedControls (roster : Roster) (dates : List EpochFrame.AcceptedDate)
    (published : Publication) : Prop where
  originalOrder : dates.map EpochFrame.AcceptedDate.original = roster.rows
  publicationOrder : dates.map EpochFrame.AcceptedDate.identityProjection = published.temporalTargets
  exactSupports : ∀ row ∈ dates, row.coordinates.bp = EpochFrame.originalTarget row.original ∧
    row.coordinates.ce.realSupport = row.coordinates.bp.realSupport ∧
    row.coordinates.kiloyear.realSupport = row.coordinates.bp.realSupport ∧
    row.coordinates.roundtrip.realSupport = row.coordinates.bp.realSupport
  sharedAge : ∀ first ∈ dates, ∀ second ∈ dates, first.original.group = second.original.group →
    let joint := first.original.group.sharedAgePMF
    (∀ pair ∈ joint.support, pair.1 = pair.2) ∧
      joint.map Prod.fst = first.original.group.agePMF ∧
      joint.map Prod.snd = second.original.group.agePMF
  covarianceNonnegative : ∀ weights : Fin roster.rows.length → ℚ,
    0 ≤ ∑ i, ∑ j, weights i * weights j *
      registeredPairCovariance (roster.rows.get i).group (roster.rows.get j).group

theorem original_dated_controls {pins protocolBytes contextBytes chronology fossils published}
    (original : FromOriginal pins protocolBytes contextBytes chronology fossils published) :
    ∃ protocol context roster dates,
      Grammar.ByteDocument protocolBytes protocol ∧ Grammar.ByteDocument contextBytes context ∧
      checkSources pins protocol context chronology fossils = some () ∧ checkUncertainty protocol = some () ∧
      reconstruct protocol chronology = some roster ∧ EpochFrame.replayCoordinates context roster = some dates ∧
      DatedControls roster dates published := by
  obtain ⟨protocol, context, roster, _, _, protocolSource, contextSource, checked, consequences⟩ := original
  have projection := (EpochFrame.replayCoordinates_projection context roster).trans checked.temporalFrame
  obtain ⟨dates, retained, publishedOrder⟩ := Option.map_eq_some_iff.mp projection
  obtain ⟨originalOrder, support⟩ := EpochFrame.replayCoordinates_actual_support retained
  refine ⟨protocol, context, roster, dates, protocolSource, contextSource, checked.sources,
    checked.uncertainty, checked.dateRoster, retained,
    ⟨originalOrder, publishedOrder, support, ?_, consequences.sharedCovariance⟩⟩
  intro first _ second _ sameGroup
  exact EpochFrame.AcceptedDate.shared_age_law first second sameGroup

#print axioms original_dated_controls

end GeoLean.Historical.E2EChronologySource
