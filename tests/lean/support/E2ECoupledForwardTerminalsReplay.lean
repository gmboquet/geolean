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

private def getField (value : Value) (key : String) : Option Value := do
  let .object fields := value | none
  Fields.field? fields key

private def digestField (value : Value) (key : String) : Option String := do
  let .string digest ← getField value key | none
  return digest

private def replaceFields (value : Value) (changes : List (String × Value)) : Value :=
  match value with
  | .object fields => .object (fields.map fun (name, current) => (name, (changes.lookup name).getD current))
  | _ => value

private def rational (value : ℚ) : Value := .string s!"{value.num}/{value.den}"

private def encodeBand (band : ℚ × ℚ) : Value :=
  .object [("lower", rational band.1), ("upper", rational band.2)]

private def legacyFields (report : Value) :
    Option (E2EForwardPublication.Custody × Value × Value) := do
  let diffusion ← getField report "diffusion"
  let reservoirs ← getField report "reservoirs"
  let forcing ← getField reservoirs "registered_reservoir_forcing"
  let pins ← E2EForwardPublication.Custody.mk <$> digestField diffusion "model_sha256" <*>
    digestField reservoirs "reservoir_model_sha256" <*> digestField forcing "registration_sha256" <*>
    digestField forcing "fem_packet_sha256" <*> digestField forcing "sampling_model_sha256"
  return (pins, reservoirs, forcing)

private def localReport {limits bits execution alignment alignmentPin registrationPin base claim}
    (original : E2ECoupledForwardTerminals.OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim)
    (legacy : Value) (reservoirs forcing : Value) : Option (Value × Value) := do
  let model ← GeoLean.E2EDiffusionMean.decodeProtocolModel original.protocol
  let expected := E2ECoupledForwardTerminals.reference original.projection model
  let terminalRows := Value.object (expected.terminals.map fun (name, slow, fast) =>
    (name, .object [("reservoir_slow", encodeBand slow), ("reservoir_fast", encodeBand fast)]))
  let coupled := replaceFields forcing [
    ("kind", .string E2EForwardPublication.ForcingLaw.coupled.tag),
    ("scale", rational 1), ("effective_gain", rational base.registration.gain),
    ("continuum_qoi_enclosure", encodeBand expected.continuum),
    ("shared_derivative_shift_enclosure", encodeBand expected.derivativeShift),
    ("sampling_model_sha256", .string base.registration.affineSourceSha256)]
  let reservoirs := replaceFields reservoirs [
    ("reservoir_model_sha256", .string base.registration.affineSourceSha256),
    ("terminal_time", rational expected.terminalTime), ("terminal_enclosures", terminalRows)]
  return (replaceFields legacy [("reservoirs", replaceFields reservoirs [("registered_reservoir_forcing", coupled)])], coupled)

private def checkReports {limits bits execution alignment alignmentPin registrationPin base claim}
    (original : E2ECoupledForwardTerminals.OriginalProjection limits bits execution alignment alignmentPin registrationPin base claim)
    (legacyDirectory : String) : IO Unit := do
  let sourceBytes ← read legacyDirectory "source-protocol.json"
  let legacyBytes ← read legacyDirectory "forward_uq.json"
  let some source := Fields.decodeBytes some sourceBytes limits | throw (IO.userError "Invalid forward source")
  let some legacy := Fields.decodeBytes some legacyBytes limits | throw (IO.userError "Invalid retained report")
  let some (legacyPins, reservoirs, forcing) := legacyFields legacy | throw (IO.userError "Invalid legacy roles")
  unless (E2EForwardPublication.replay bits legacyPins source original.protocol base.registration claim.lower claim.upper
    legacy).isSome do
    throw (IO.userError "The historical scaled report replay failed")
  IO.println "Replayed the original historical scaled report"
  let pins := { legacyPins with
    reservoirModel := base.registration.affineSourceSha256
    samplingModel := base.registration.affineSourceSha256 }
  let check := fun (reportBytes : List UInt8) =>
    (E2ECoupledForwardTerminals.checkPublication original pins ⟨sourceBytes, reportBytes⟩).isSome
  if check legacyBytes then
    throw (IO.userError "The coupled replay accepted the original historical report")
  let some (report, coupled) := localReport original legacy reservoirs forcing |
    throw (IO.userError "Could not make the local coupled report")
  let encode := fun value => Canonical.canonicalEncodeFast value limits
  let .ok bytes := encode report | throw (IO.userError "The local coupled report could not be encoded")
  unless check bytes do
    throw (IO.userError "The local coupled report was refused")
  IO.println "Accepted exact coupled terminal rows from the local report bytes"
  let some coupledReservoirs := getField report "reservoirs" | throw (IO.userError "Missing local reservoir report")
  let withReservoirs := fun changes => replaceFields report [("reservoirs", replaceFields coupledReservoirs changes)]
  let withForcing := fun changes =>
    withReservoirs [("registered_reservoir_forcing", replaceFields coupled changes)]
  let controls := [
    ("legacy forcing tag", withForcing [("kind", .string E2EForwardPublication.ForcingLaw.scaled.tag)]),
    ("attenuated gain", withForcing [("effective_gain", rational (base.registration.gain / 2))]),
    ("foreign FEM packet", withForcing [("fem_packet_sha256", .string base.registration.affineSourceSha256)]),
    ("changed terminal time", withReservoirs [("terminal_time", rational (base.result.final.time + 1/16))]),
    ("stale terminal rows", withReservoirs [("terminal_enclosures", (getField reservoirs "terminal_enclosures").getD .null)]),
    ("observed-outcome projection", replaceFields report [("observations_used_in_projection", .bool true)])]
  for (name, modified) in controls do
    let .ok modifiedBytes := encode modified | throw (IO.userError s!"Could not encode {name}")
    if check modifiedBytes then
      throw (IO.userError s!"Coupled publication accepted {name}")
    IO.println s!"Coupled publication refused {name}"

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
  let directory :: alignmentPin :: registrationPin :: affinePin :: rest := args |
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
  match rest with
  | [] => pure ()
  | [legacyDirectory] => checkReports checked legacyDirectory
  | _ => throw (IO.userError "Supply at most one retained forward publication directory")
