import GeoLean.FEM.MixedSquareReplay

namespace GeoLean.ResolvedFEMForeignLoadFixture

open GeoLean.Wire GeoLean.FEM.MixedSquareReplay

private def limits : Limits := {bytes := 32768}

private def report : String := include_str "../../fixtures/e2e_two_cell/numerical_result.json"
private def request : String := include_str "../../fixtures/e2e_two_cell/request.json"
private def changed : String := include_str "../../fixtures/e2e_two_cell/foreign-load-request.json"

private def read (original : String) : Option Value :=
  (parseBytes original.toUTF8.data.toList limits).toOption

private def observedLoads (text : String) : Option (List ℚ) := do
  let decoded ← (read text).bind (GeoLean.FEM.AnisotropicSource.Wire.decodeRequest 4096)
  return decoded.model.loads

private def attempted (text : String) : Option Replayed := do
  replay 4096 (← read report) (← read text) ⟨3 / 16, 3 / 32, -(125 / 64), 131 / 64⟩

#guard observedLoads request == some [3, 9 / 4]
#guard observedLoads changed == some [3, 7 / 4]
#guard (attempted request).isSome
#guard (attempted changed).isNone

end GeoLean.ResolvedFEMForeignLoadFixture
