import GeoLean.Minerals.R03.DirectedDrainageResponseFixture

namespace GeoLean.Minerals.R03.DirectedDrainageResponseNegativeFixture

open GeoLean.Minerals.R03.DirectedDrainageResponse
open GeoLean.Minerals.R03.DirectedDrainageResponseFixture

def changed : Original := ⟨"sha256:51c3c5b0b1c01b332df1598b5f4bc8736014edddc680461b5d98155c588bf2b4",
  (include_str "report-pumping-for-drainage.json").toUTF8.data.toList⟩

def variant : Documents := { documents with report := changed }

#guard observe (targetSelection variant) variant = .rejected .responseMismatch
#eval observe (targetSelection variant) variant

end GeoLean.Minerals.R03.DirectedDrainageResponseNegativeFixture
