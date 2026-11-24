import WaterCarbonPrefix

namespace GeoLean.WaterCarbonPrefixFixture

open GeoLean.Coupling.WaterCarbonPrefix

-- The translated original clock retains widths 2 and 1.
def translatedSupport : Support :=
  { support with commonClock := ⟨"sha256:55f0509c7dde25013c122d31722c5aeddcc4e7002720b7065d463b4636e8d763", 38⟩ }

theorem translated_clock_is_distinct : translatedSupport.commonClock ≠ support.commonClock := by
  decide +kernel

theorem same_widths_foreign_clock_refused :
    (check support translatedSupport weights width).isNone = true := by
  decide +kernel

#print axioms translated_clock_is_distinct
#print axioms same_widths_foreign_clock_refused

end GeoLean.WaterCarbonPrefixFixture
