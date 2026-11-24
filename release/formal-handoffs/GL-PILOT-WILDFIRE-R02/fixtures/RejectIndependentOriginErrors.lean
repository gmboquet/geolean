import GeoLean.Wildfire.R02.SharedOriginPerimeterFixture

namespace GeoLean.Wildfire.R02.SharedOriginPerimeterNegativeFixture

open GeoLean.Wildfire.R02.SharedOriginPerimeterMAE
open GeoLean.Wildfire.R02.SharedOriginPerimeterFixture

def changed : Original := ⟨"sha256:375bc4058c3f11ce51b0408f639ac5a9312e22b9d570ecebd41ed487c4ae687f",
  (include_str "result-independent-origin-errors.json").toUTF8.data.toList⟩

def variant : Documents := { documents with result := changed }

#guard observe variant = .rejected .scoreMismatch
#eval observe variant

end GeoLean.Wildfire.R02.SharedOriginPerimeterNegativeFixture
