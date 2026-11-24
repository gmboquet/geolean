import GeoLean.Scientific.MeasureSource

namespace GeoLean.OriginalLegacyMeasureDimensionFixture

open GeoLean.Scientific GeoLean.Scientific.MeasureSource GeoLean.Wire

private def original : List UInt8 :=
  (include_str "../../fixtures/legacy_measure_dimension/axes.json").toUTF8.data.toList

private def limits : Limits := { bytes := 64, depth := 4, nodes := 16 }

private def declared : Dimension := ⟨-127, 2, -3, 4, -5, 6, 127⟩

theorem original_canonical_rational_axes :
    (Fields.decodeBytes canonicalDimension? original limits).map List.ofFn =
      some ([-127, 2, -3, 4, -5, 6, 127] : List ℚ) := by
  decide +kernel

theorem original_legacy_byte_correspondence :
    ∃ document,
      Grammar.ByteDocument original document ∧ Grammar.Admissible limits original document ∧
      document = .array ((Dimensions.integerWire declared).map Value.integer) ∧
      canonicalDimension? document = some (Dimensions.embed declared) := by
  have decoded : Fields.decodeBytes dimension? original limits = some declared := by decide +kernel
  obtain ⟨document, source, admissible, adapted⟩ := Fields.decodeBytes_sound decoded
  obtain ⟨axes, bounded⟩ := integerDimension_exact.mp adapted
  exact ⟨document, source, admissible, axes, canonicalDimension_exact.mpr ⟨declared, axes, bounded, rfl⟩⟩

#print axioms original_canonical_rational_axes
#print axioms original_legacy_byte_correspondence

end GeoLean.OriginalLegacyMeasureDimensionFixture
