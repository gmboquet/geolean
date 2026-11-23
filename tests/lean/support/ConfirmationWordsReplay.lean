import GeoLean.RecordedRun.ConfirmationWords

open GeoLean.RecordedRun.ConfirmationWords

def main (args : List String) : IO Unit := do
  let [directory, request, procedure, registrationHead, issuer, source, key] := args
    | throw (IO.userError "Expected the witnessed campaign directory and six checked identities")
  let root := System.FilePath.mk directory
  let projection ← IO.FS.readBinFile (root / "projection.json")
  let originalRequest ← IO.FS.readBinFile (root / "request.json")
  let transcript ← IO.FS.readBinFile (root / "transcript.json")
  let outcomes ← IO.FS.readBinFile (root / "outcomes.json")
  let originals : Originals := ⟨projection.data.toList, originalRequest.data.toList,
    transcript.data.toList, outcomes.data.toList⟩
  let pins : Pins := ⟨request, procedure, registrationHead, ⟨issuer, source, key⟩⟩
  let some result := replay pins originals {bytes := 4 * 1024 * 1024, nodes := 250000, depth := 32}
    | throw (IO.userError "Witnessed confirmation originals rejected")
  let counts := [result.words.length, result.words.countP Option.isNone, result.witnessed.witnessSequence]
  IO.println (String.intercalate "," (counts.map toString))
