import GeoLean.Dynamics.E2ECoupledForwardTerminals
import GeoLean.Proof.CoupledStudyCoverage

open GeoLean.Wire GeoLean.Dynamics GeoLean.FEM
open GeoLean.Proof.CoupledStudyCoverage (SameSelection checkEndpoint)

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

private def checkSelections (protocol : List UInt8) (alignmentPin registrationPin affinePin : String) : IO Unit := do
  let pins : SharedAgeInverseInputs.Custody :=
    ⟨⟨"execution", alignmentPin, "fem", 2, "identification", "posterior"⟩,
      ⟨affinePin, "chronology", "readouts", registrationPin⟩, ⟨"execution", "chronology", "fossils"⟩⟩
  let source : SharedAgeInverseInputs.OriginalRequest := {
    inverse := {
      protocol
      alignment := []
      numerical := []
      request := []
      registration := []
      affine := []
      baseTrajectory := []
      basePublication := []
      chronology := []
      readouts := []
      inverse := []
      histories := []
    }
    observationContext := []
    fossils := []
  }
  let anchors : GeoLean.Statistics.SharedStudyCoverage.Anchors :=
    ⟨"execution", alignmentPin, "fem", registrationPin, "sampling model", affinePin,
      "posterior", "proposal", 2, true, 1, 1⟩
  unless decide (SameSelection protocol source pins anchors) do
    throw (IO.userError "Refused matching execution and inverse selections")
  if decide (SameSelection (protocol ++ [32]) source pins anchors) then
    throw (IO.userError "Accepted reserialized execution")
  if decide (SameSelection protocol source pins { anchors with posterior := "foreign" }) then
    throw (IO.userError "Accepted another fitted posterior selection")
  IO.println "Refused reserialized execution and a foreign posterior selection"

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
  checkSelections protocol alignmentPin registrationPin affinePin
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
  unless checked.projection.firstName == checked.projection.primaryName do
    throw (IO.userError "The retained original must be the first projected history")
  match checkEndpoint (base := base.input) checked.projection.first checked.alignment fem.packet 4096 16384 history with
  | .ok _ => IO.println "Accepted the primary original trajectory"
  | .error reason => throw (IO.userError s!"Primary original trajectory refused: {repr reason}")
  match checkEndpoint (base := base.input) checked.projection.second checked.alignment fem.packet 4096 16384 history with
  | .error .candidateLaw => IO.println "Refused the primary original in the other history's row"
  | _ => throw (IO.userError "Expected a candidate-law refusal for the transplanted original")
  let some later := E2ECoupledForwardTerminals.projectHistory checked.protocol base.input.history
    base.registration fem.claim.lower fem.claim.upper (base.result.final.time + 1/16) checked.projection.firstName |
    throw (IO.userError "Could not project the changed horizon control")
  match checkEndpoint (base := base.input) later checked.alignment fem.packet 4096 16384 history with
  | .error .horizon => IO.println "Refused a projected row at a different horizon"
  | _ => throw (IO.userError "Expected a horizon refusal for the changed row")
