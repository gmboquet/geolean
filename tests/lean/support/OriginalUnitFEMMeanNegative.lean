import tests.lean.accept.OriginalUnitFEMMean

namespace GeoLean.OriginalUnitFEMMeanNegativeFixture

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Proof.Program
open GeoLean.OriginalUnitFEMMeanFixture

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private def changed : List UInt8 :=
  (include_str "../../fixtures/w48_unit_fem_mean/changed-unit-request.json").toUTF8.data.toList

private def limits : Limits := ⟨16384, 128, 2000000, 8192⟩

private def selectionAndUnit (request : Request) : Option (String × Nat × String × ℚ) :=
  match request.claim with
  | .atom (.unitFEMMean 1 claim) => some (request.source, request.index, request.reference, claim.units ⟨0, by decide⟩)
  | _ => none

theorem changed_unit_decodes_for_original_root :
    (decodeBytes (GeoLean.Proof.Source.request? 4096 32) changed limits).bind selectionAndUnit =
      some ("sha256:78f32c9e2fe86461d771c022bf3cd305be8b3779a8d95db84fa785723554578d", 0,
        "sha256:e45b995fb7426222e79ed0c5dd026f39f318519feedff0f96d13810dc782c2ba", 5) := by
  decide +kernel

#guard !acceptsRequest changed
#eval acceptsRequest changed

#print axioms changed_unit_decodes_for_original_root

end GeoLean.OriginalUnitFEMMeanNegativeFixture
