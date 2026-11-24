import GeoLean.Oil.R04.FlowStrengthResponseFixture

namespace GeoLean.Oil.R04.FlowStrengthResponseNegativeFixture

open GeoLean.Oil.R04.FlowStrengthResponse
open GeoLean.Oil.R04.FlowStrengthResponseFixture

def changed : Original := ⟨"sha256:7db9caffae8522d6cc264509b22c61f5798b06bb2d00d4f8377d1a1a9b3ce915",
  (include_str "report-tube-outside-domain.json").toUTF8.data.toList⟩

def variant : Documents := { documents with report := changed }

#guard observe (targetSelection variant) variant = .rejected .tubeOutsideBranch
#eval observe (targetSelection variant) variant

end GeoLean.Oil.R04.FlowStrengthResponseNegativeFixture
