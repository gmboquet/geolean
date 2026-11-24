import GeoLean.RecordedRun

namespace GeoLean.WitnessedAcquisitionLawFixture

open GeoLean.RecordedRun GeoLean.Statistics.SharedHistoryCoverage

private def pins : ConfirmationWords.Pins :=
  ⟨"sha256:87c86d323312a59930a629ff1d521c3cf38f3c291ba616d1d601d474daa79303",
   "sha256:267c4213bd2ebacc582b90660ec1bd48822d02673d77ea0a337169bc0273854f",
   "sha256:ff7dc35bef66ef5f03d8fde4286796f04832715033e66131e3aff16fcaed1bc8",
   ⟨"fixture:independent-words",
    "sha256:073171f7f5e1438ae632cb252bda87d19e1bfab1a0ba309e91bdd645886f24ea",
    "sha256:fd66a185bfff4f3a15de919c1ba737542fc140201351b464673a4c047370f074"⟩⟩

private def limits : Wire.Limits := { bytes := 4 * 1024 * 1024, nodes := 250000, depth := 48 }

/-- The synthetic fixture uses the certificate's own word law. Posterior and
reference premises remain explicit, as does the retention rule. -/
theorem accepts_originals_with_conditional_coverage {raw result}
    (accepted : replayWitnessedStatistics pins raw limits = .ok result)
    (weight : ℝ) (a b : Target → ℝ)
    (posterior : result.fitted.design.posterior.Contains weight)
    (refs : ∀ j, (result.fitted.design.first j).Contains (a j) ∧
      (result.fitted.design.second j).Contains (b j))
    (retain : Words result.fitted.design → Fin result.fitted.design.params.count → Bool) :
    (∃ request execution procedure publication,
      Wire.Grammar.ByteDocument raw.witness.request request ∧
      ConfirmationWords.decodeRequest pins result.witness.witnessed.campaign request = some () ∧
      Wire.Fields.decodeBytes some raw.execution limits = some execution ∧
      Wire.Fields.decodeBytes some raw.procedure limits = some procedure ∧
      decodeFittedDesign procedure = some result.fitted ∧
      Wire.Grammar.ByteDocument raw.publication publication ∧
      checkPublishedStatistics result.fitted.design result.counts execution pins.procedure
        result.witness publication = some result.published) ∧
    decodeConfirmationWords result.witness.words = some result.slots.val ∧
    (result.published.coverage : ℝ) ≤ (law result.fitted.design.params.count).real {words | ∀ j,
      (report result.fitted.design (tally result.fitted.design words (retain words)) j).interval.Contains
        (mix weight (a j) (b j))} := by
  obtain ⟨⟨request, execution, procedure, publication, requestDocument, _, requestChecked,
    executionRead, procedureRead, fittedRead, publicationDocument, _, publicationChecked⟩, _, trace, bound⟩ :=
    witnessed_coverage_matches_selected_acquisition accepted
      (law result.fitted.design.params.count) rfl weight a b posterior refs retain
  exact ⟨⟨request, execution, procedure, publication, requestDocument, requestChecked, executionRead,
    procedureRead, fittedRead, publicationDocument, publicationChecked⟩, trace, bound⟩

/-- Observe replay of the exact documents prepared by the independently
pinned synthetic host fixture. The output also records the unavailable slot. -/
def run (directory : System.FilePath) : IO Unit := do
  let read := fun name => do
    let bytes ← IO.FS.readBinFile (directory / name)
    pure bytes.data.toList
  let witness : ConfirmationWords.Originals := ⟨← read "projection.json", ← read "request.json",
    ← read "transcript.json", ← read "outcomes.json"⟩
  let raw : StatisticalOriginals :=
    ⟨witness, ← read "execution.json", ← read "procedure.json", ← read "statistics.json"⟩
  let .ok result := replayWitnessedStatistics pins raw limits
    | throw (IO.userError "Pinned witnessed statistical fixture rejected")
  let counts := [result.witness.words.length, result.counts.hits, result.counts.misses,
    result.counts.failed, result.witness.witnessed.witnessSequence]
  let coverage := result.published.coverage
  let summary := String.intercalate "," (counts.map toString ++ [s!"{coverage.num}/{coverage.den}"])
  unless summary == "256,128,127,1,771,19/20" do
    throw (IO.userError ("Unexpected witnessed fixture output " ++ summary))
  IO.println summary

#print axioms accepts_originals_with_conditional_coverage

end GeoLean.WitnessedAcquisitionLawFixture

def main (args : List String) : IO Unit := do
  let [directory] := args
    | throw (IO.userError "Expected one prepared fixture directory")
  GeoLean.WitnessedAcquisitionLawFixture.run ⟨directory⟩
