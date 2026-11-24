import GeoLean.HAB.R02.CensoredFieldComparisonFixture

namespace GeoLean.HAB.R02.CensoredFieldComparisonNegativeFixture

open GeoLean.HAB.R02.CensoredFieldComparison
open GeoLean.HAB.R02.CensoredFieldComparisonFixture

def changed : Original := ⟨"sha256:45fd0e8a433bd1850e40b53379711f9e0c1e585f8f927d9153460ccae7dcaa14",
  (include_str "result-incorrectly-definite.json").toUTF8.data.toList⟩

def variant : Documents := { documents with result := changed }

#guard observe variant = .rejected .comparisonMismatch
#eval observe variant

end GeoLean.HAB.R02.CensoredFieldComparisonNegativeFixture
