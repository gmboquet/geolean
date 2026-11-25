import GeoLean.General.SolverReplay

namespace GeoLean.DirectedSolverOriginalFixture

open GeoLean.General.LinearSystem GeoLean.General.SolverReplay
open GeoLean.Wire
open scoped BigOperators

def packet : List UInt8 :=
  (include_str "../../fixtures/solver_replay/directed-binary32-packet.json").toUTF8.data.toList

def request : List UInt8 :=
  (include_str "../../fixtures/solver_replay/dominance-request.json").toUTF8.data.toList

def limits : Limits := {bytes := 8192}

def observation : Option (ℚ × ℚ × ℚ × ℚ) := do
  let accepted ← (replay packet request limits 4096).toOption
  let .ieee original := accepted.witness | none
  let enclosure ← IEEE.checkEnclosure original.linear.residualUpper original.residualEnclosure
  let squaredResidual : ℚ := ∑ i, residual original.linear.approximation i ^ 2
  return (enclosure.lower.rational, enclosure.upper.rational, squaredResidual, accepted.radius)

#guard observation == some (13981013 / 8388608, 6990507 / 4194304, 2, 5 / 6)

end GeoLean.DirectedSolverOriginalFixture
