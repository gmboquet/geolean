import GeoLean.OneStrata.R01.OriginalFusionWords

namespace GeoLean.OriginalFusionWordsFixture
open GeoLean.OneStrata.R01.OriginalFusionWords

private def word (width bits : Nat) : List UInt8 :=
  (List.range width).map (fun offset => UInt8.ofNat ((bits / 256^offset) % 256))

private def globalRows := List.replicate 4 0x3f000000
private def logs := List.replicate 4 0xbf317218
private def localRows := [0x3f800000, 0xbf800000, 0xbf800000, 0x3f800000]
private def productRows := [0x3f000000, 0xbf000000, 0xbf000000, 0x3f000000]
private def fusedRows := [0xbe45c860, 0xbf98b90c, 0xbf98b90c, 0xbe45c860]

private def f32 := Formats.mk .float32 .float32 .float32
private def fixture : Tensors :=
  ⟨globalRows.flatMap (word 4), globalRows.flatMap (word 4), logs.flatMap (word 4),
    localRows.flatMap (word 4), productRows.flatMap (word 4), fusedRows.flatMap (word 4), word 8 0x3fe0000000000000⟩

theorem original_two_context_rows : replay f32 4 (1/2) false fixture = some () := by decide +kernel

theorem altered_product_refused :
    replay f32 4 (1/2) false {fixture with scaledLocal := word 4 0x3f400000 ++ fixture.scaledLocal.drop 4} =
      none := by decide +kernel

theorem changed_scale_or_extent_refused :
    replay f32 4 (1/4) false fixture = none ∧
    replay f32 4 (1/2) false {fixture with fusedLogits := fixture.fusedLogits.dropLast} = none := by decide +kernel

private def f16 := Formats.mk .float16 .float16 .float16
private def halfMasked : Tensors :=
  ⟨word 2 0, word 2 0, word 2 0xfc00, word 2 0, word 2 0x8000, word 2 0xfc00, word 8 0x8000000000000000⟩

theorem disabled_context_keeps_negative_zero_and_support :
    replay f16 1 0 true halfMasked = some () ∧
    replay f16 1 0 true {halfMasked with scaledLocal := word 2 0} = none ∧
    replay f16 1 0 true {halfMasked with fusedLogits := word 2 0} = none := by decide +kernel

theorem finite_nearest_preserves_ties_sign_and_overflow :
    nearest .float16 (1 + 1/2048) = some 0x3c00 ∧
    nearest .bfloat16 (1 + 1/256) = some 0x3f80 ∧
    nearest .float16 (-1 / 2^25) = some 0x8000 ∧
    nearest .float16 65519 = some 0x7bff ∧
    nearest .float16 65520 = none := by decide +kernel

#print axioms original_two_context_rows
#print axioms altered_product_refused
#print axioms changed_scale_or_extent_refused
#print axioms disabled_context_keeps_negative_zero_and_support
#print axioms finite_nearest_preserves_ties_sign_and_overflow

end GeoLean.OriginalFusionWordsFixture
