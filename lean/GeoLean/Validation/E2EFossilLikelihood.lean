import GeoLean.Statistics.E2EObservationReplay

/-! Count-band evidence with the original attachment selection and dating
support retained in the same witness as the ordered fossil CSV cells. -/
namespace GeoLean.Validation.E2EFossilLikelihood

open GeoLean.Wire
open GeoLean.Statistics
open E2EFossilCounts E2EObservationReplay

/-- The original protocol, context and attachment checks apply to the exact
ordered cells and complete published count bands used by the likelihood proof. -/
theorem source_bound_count_bands
    {pins : SourcePins} {protocolBytes contextBytes chronology fossils : List UInt8}
    {publication : Publication}
    (verified : FromOriginal pins protocolBytes contextBytes chronology fossils publication) :
    ∃ protocol context roster observations terms cells,
      Grammar.ByteDocument protocolBytes protocol ∧
      Grammar.ByteDocument contextBytes context ∧
      checkSources pins protocol context chronology fossils = some () ∧
      checkUncertainty protocol = some () ∧
      E2EChronologyObservations.reconstruct protocol chronology = some roster ∧
      readOriginalRoster fossils = some observations ∧
      reconstructValues protocol fossils = some terms ∧
      originalCountCells fossils = some cells ∧
      List.Forall₂ (fun input (row : OriginalCountRow) => row.SourceCells input) cells observations ∧
      publication.countBands.map CountBand.key = observedKeys terms ∧
      Consequences roster observations terms publication := by
  obtain ⟨protocol, context, roster, observations, terms, protocolSource, contextSource, checked,
    consequences⟩ := verified
  obtain ⟨cells, readCells, sourceCells⟩ := readOriginalRoster_sourceCells checked.fossilRoster
  exact ⟨protocol, context, roster, observations, terms, cells, protocolSource, contextSource,
    checked.sources, checked.uncertainty, checked.dateRoster, checked.fossilRoster, checked.countTerms,
    readCells, sourceCells, checked.completeBands, consequences⟩

#print axioms source_bound_count_bands

end GeoLean.Validation.E2EFossilLikelihood
