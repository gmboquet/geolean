import GeoLean.Statistics.RegisteredJointConfirmation

open GeoLean.Statistics.RegisteredJointConfirmation

set_option maxRecDepth 100000

def main (args : List String) : IO Unit := do
  let [directory, registrationDigest, tapeDigest, protocolDigest, requestDigest] := args
    | throw (IO.userError "Expected directory, registration, tape, protocol and request digests")
  let input := System.FilePath.mk directory
  let frozen ← IO.FS.readBinFile (input / "registration.json")
  let protocol ← IO.FS.readBinFile (input / "protocol.json")
  let request ← IO.FS.readBinFile (input / "fit-request.json")
  let originalReport ← IO.FS.readBinFile (input / "report.json")
  let tape ← IO.FS.readBinFile (input / "tape.bin")
  let some registration := replayRegistration frozen.data.toList
    | throw (IO.userError "Registration rejected")
  let some () := replayFitting registration ⟨protocolDigest, requestDigest⟩
      frozen.data.toList protocol.data.toList request.data.toList
    | throw (IO.userError "Fitting or partition binding rejected")
  let some report := replayReport registration.science tape.data registrationDigest tapeDigest originalReport.data.toList
    | throw (IO.userError "Campaign report rejected")
  IO.println (String.intercalate "," ((report.campaigns.map Campaign.gradual).map toString))
  IO.println report.successful
