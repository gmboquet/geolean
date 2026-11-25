import DirectedSolverOriginalFixture

namespace GeoLean.DirectedSolverInwardUpperFixture

open GeoLean.DirectedSolverOriginalFixture
open GeoLean.General.SolverReplay

def packetWithInwardUpper : List UInt8 :=
  (include_str "../../fixtures/solver_replay/directed-binary32-inward-upper.json").toUTF8.data.toList

def result : Option Refusal :=
  match replay packetWithInwardUpper request limits 4096 with
  | .error reason => some reason
  | .ok _ => none

#guard result == some .arithmetic

end GeoLean.DirectedSolverInwardUpperFixture
