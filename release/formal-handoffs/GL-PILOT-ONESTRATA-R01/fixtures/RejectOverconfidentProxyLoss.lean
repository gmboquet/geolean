import GeoLean.OneStrata.R01.ProtectedProxyFixture

namespace GeoLean.OneStrata.R01.ProtectedProxyNegativeFixture

open GeoLean.OneStrata.R01.ProtectedProxyLossSource
open GeoLean.OneStrata.R01.ProtectedProxyFixture

def changed : Original :=
  ⟨"sha256:85e67e6403aabb5f2722b68b794d057c94b244652157cf9e84fb90453b08d4f9",
    (include_str "endpoint-overconfident.json").toUTF8.data.toList⟩

def changedSelection : Selected := { selected with endpoint := changed.measuredDigest }
def changedOriginals : Originals := { originals with endpoint := changed }

#guard resultOf changedSelection changedOriginals = .rejected .endpointMismatch
#eval resultOf changedSelection changedOriginals

end GeoLean.OneStrata.R01.ProtectedProxyNegativeFixture
