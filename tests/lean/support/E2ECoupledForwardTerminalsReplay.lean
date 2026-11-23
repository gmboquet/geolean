import GeoLean.Dynamics.E2ECoupledForwardTerminals
import GeoLean.Dynamics.E2EForwardPublication

open GeoLean.Wire GeoLean.Dynamics GeoLean.FEM

/-! Development replay for the retained two-cell fixture. The host selects and
measures the staged public originals before starting this runner. -/
private def read (directory name : String) : IO (List UInt8) := do
  let bytes ← IO.FS.readBinFile (System.FilePath.mk directory / name)
  return bytes.data.toList

private def document (directory name : String) : IO Value := do
  let bytes ← read directory name
  let some value := Fields.decodeBytes some bytes {} | throw (IO.userError s!"Invalid original {name}")
  return value

private def outward (band : ℚ × ℚ) : Int × Int := ((1000 * band.1).floor, (1000 * band.2).ceil)

def main (args : List String) : IO Unit := do
  let [directory, alignmentPin, registrationPin, affinePin] := args |
    throw (IO.userError "Select a fixture directory and the alignment, registration and affine source pins")
  let numerical ← document directory "numerical.json"
  let request ← document directory "request.json"
  let registration ← document directory "registration.json"
  let affine ← document directory "affine.json"
  let history ← document directory "history.json"
  let publication ← document directory "publication.json"
  let protocol ← read directory "execution-protocol.json"
  let alignment ← read directory "alignment.json"
  let bounds : MixedSquareReplay.RequestedBounds := ⟨1/6, 1/12, -47/24, 49/24⟩
  let some fem := MixedSquareReplay.replay 4096 numerical request bounds |
    throw (IO.userError "Registered FEM fixture refused")
  let some base := RegisteredFEMPublication.replay 4096 16384 registrationPin affinePin
    numerical registration affine history publication fem.packet fem.claim |
    throw (IO.userError "Registered base trajectory fixture refused")
  let some checked := E2ECoupledForwardTerminals.projectOriginal {} 4096 protocol alignment alignmentPin registrationPin
    base fem.claim | throw (IO.userError "Registered coupled projection refused")
  unless (E2ECoupledForwardTerminals.project 4096 checked.protocol checked.alignment "foreign" registrationPin
    base fem.claim).isNone do
    throw (IO.userError "Foreign alignment selection accepted")
  let stale := { base with result.final.time := base.result.final.time + 1 }
  unless (E2ECoupledForwardTerminals.project 4096 checked.protocol checked.alignment alignmentPin registrationPin
    stale fem.claim).isNone do
    throw (IO.userError "Changed registered terminal time accepted")
  IO.println s!"primary {checked.projection.primaryName}"
  IO.println s!"terminal {base.result.final.time}"
  for (name, row) in checked.projection.rows do
    IO.println s!"{name}: {repr (outward row.slow, outward row.fast)}"
