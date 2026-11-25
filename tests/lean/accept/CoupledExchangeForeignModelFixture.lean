import CoupledExchangeOriginalFixture

namespace GeoLean.CoupledExchangeForeignModelFixture

open GeoLean.CoupledExchangeOriginalFixture
open GeoLean.Dynamics.RegisteredReplay

def packetWithForeignModel : Bytes :=
  (include_str "../../fixtures/registered_dynamics/exchange-foreign-model.json").toUTF8.data.toList

def result : Option Failure :=
  match check budget (.affineExchange 256 selected cap packetWithForeignModel) with
  | .error reason => some reason
  | .ok _ => none

#guard result == some (.exchange .originalMismatch)

end GeoLean.CoupledExchangeForeignModelFixture
