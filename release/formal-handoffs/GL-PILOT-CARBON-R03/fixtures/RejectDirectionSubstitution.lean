import GeoLean.Carbon.R03.DirectedGrossWorksheetFixture

namespace GeoLean.Carbon.R03.DirectedGrossWorksheetNegativeFixture

open GeoLean.Carbon.R03.DirectedGrossWorksheet
open GeoLean.Carbon.R03.DirectedGrossWorksheetFixture

def changed : Original := ⟨"sha256:9e9541f12f296e12e730daaa6a341a81239d4882561934f2d289c03e8ddbba70",
  (include_str "measurement-reversed-direction.json").toUTF8.data.toList⟩

def variant : Documents := { documents with measurement := changed }

#guard observe (targetSelection variant) variant = .rejected .sourceScopeRejected
#eval observe (targetSelection variant) variant

end GeoLean.Carbon.R03.DirectedGrossWorksheetNegativeFixture
