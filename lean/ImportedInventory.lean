import GeoLean.Composition
import GeoLean.RecordedRun

/- Administrative observation of the actual transitive module closure selected
   by Lean's importer. This is an inventory, not a binary/source correspondence
   theorem and not permission to accept untrusted producer code. -/
open Lean Elab Command in
elab "#geolean_import_inventory" : command => do
  let env ← getEnv
  let entries ← env.header.moduleNames.mapM fun name => do
    let path ← liftIO (findOLean name)
    pure <| Json.mkObj [("module", toJson name.toString), ("path", toJson path.toString)]
  logInfo m!"GEOLEAN_IMPORT_INVENTORY:{Json.compress (Json.arr entries)}"

#geolean_import_inventory
