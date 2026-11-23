import GeoLean.Statistics.SharedHistoryCoverage

open GeoLean.RecordedRun.ConfirmationWords (Originals Pins)
open GeoLean.Statistics.SharedHistoryCoverage

def refusal : StatisticsRefusal → String
  | .witness => "witness"
  | .originals => "originals"
  | .design => "design"
  | .roster => "roster"
  | .outcomes => "outcomes"
  | .publication => "publication"
  | .coverage => "coverage"

def main (args : List String) : IO Unit := do
  let [directory, request, procedure, registrationHead, issuer, source, key] := args
    | throw (IO.userError "Expected the witnessed statistics directory and six checked identities")
  let read := fun name => do
    let bytes ← IO.FS.readBinFile (System.FilePath.mk directory / name)
    pure bytes.data.toList
  let witness : Originals := ⟨← read "projection.json", ← read "request.json",
    ← read "transcript.json", ← read "outcomes.json"⟩
  let inputs : StatisticalOriginals := ⟨witness, ← read "execution.json", ← read "procedure.json", ← read "statistics.json"⟩
  let pins : Pins := ⟨request, procedure, registrationHead, ⟨issuer, source, key⟩⟩
  let result ← match replayWitnessedStatistics pins inputs {bytes := 4 * 1024 * 1024, nodes := 250000, depth := 48} with
    | .ok result => pure result
    | .error reason => throw (IO.userError ("Witnessed statistics rejected " ++ refusal reason))
  let counts := [result.witness.words.length, result.counts.failed, result.witness.witnessed.witnessSequence,
    result.counts.hits, result.counts.misses]
  let coverage := result.published.coverage
  IO.println (String.intercalate "," (counts.map toString ++ [s!"{coverage.num}/{coverage.den}"]))
