import GeoLean.Flooding.R01.GroundwaterDirections

namespace GeoLean.Flooding.R01.GroundwaterDirections.OriginalFixture

open GeoLean.Validation.SharedBiasOriginals (Document)

private def inputs : System.FilePath :=
  "release/formal-handoffs/GL-PILOT-FLOODING-R01/fixtures"

private def read (file pin : String) : IO Document := do
  let raw ← IO.FS.readBinFile (inputs / file)
  return ⟨raw.data.toList, ⟨pin, raw.size⟩⟩

private def limits : GeoLean.Wire.Limits := ⟨65536, 16, 2000, 8192⟩

private def baseline (projection ledger : Document) : Selection :=
  { projection := projection.measured
    ledger := ledger.measured
    registration := ⟨"sha256:b1891459ed240276d095a5f0f4ce79bc3d26dbd61d666a738f1fff1a2e4ed3ed", 512⟩
    model := "sha256:afb1b020c9b5798321dce9ac692f7b03cd219b1d2b3b3bc2c17ff128e0eba8e6"
    witness := "sha256:7fdec99627e67a2ed96fb4e6b3ee8d89d002f0f603cf3598b1855b057a6a4620"
    runId := "synthetic-run"
    receivingCompartment := "floodplain"
    support := ⟨"sha256:f564fa15d5fe5efdb9e0aa143ef0091a82c0324417d62efaaa570d56d0ff2643",
      "sha256:16bd2388b65066d3806a71668a2626ae2458c67f65b4182041e553434ce991ab",
      "sha256:dcca201186926dd520f0f65727348100b841b4127ea5e22e1ee71a57fd3f3e7d", (0, 3600)⟩
    interfaceName := "river-aquifer"
    accountingPeriod := (0, 1800) }

#eval show IO Unit from do
  let projection ← read "groundwater-projection.json" "sha256:110406b65fd853b478449cd8421a9fe947dd221d958c0eacca80412709bc7f52"
  let ledger ← read "coupled-ledger.json" "sha256:f1a874475309c2018a3ace7a36f784b7263e78f85d782e93456b341ad2f21b58"
  let changed ← read "coupled-ledger-changed-outflow.json" "sha256:19f9a126e0fe87cf31d7b697e842f894dfd901abe314c36f50134757c8f042d4"
  let selected := baseline projection ledger
  match checkOriginals selected ⟨projection, ledger⟩ limits with
  | .error reason => throw (IO.userError s!"The selected originals were refused: {repr reason}")
  | .ok accepted =>
    let gross := accepted.projection.val.entry.gross
    unless decide (gross.intoReceiver = (4, 6) ∧ gross.outOfReceiver = (1, 2) ∧
        gross.receiver = (2, 5) ∧ gross.donor = (-5, -2)) do
      throw (IO.userError "The selected slabs did not yield the exact directional bands")
  match checkOriginals selected ⟨projection, changed⟩ limits with
  | .error .originalMismatch => pure ()
  | _ => throw (IO.userError "A substituted original must fail its selected identity")
  let independentlyRepinned := { selected with ledger := changed.measured }
  match checkOriginals independentlyRepinned ⟨projection, changed⟩ limits with
  | .error (.directions .grossMismatch) => pure ()
  | _ => throw (IO.userError "The changed reported gross outflow must be adverse")

end GeoLean.Flooding.R01.GroundwaterDirections.OriginalFixture
