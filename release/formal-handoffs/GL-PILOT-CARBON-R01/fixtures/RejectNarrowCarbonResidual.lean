import GeoLean.Carbon.R01.PostfireCarbonBudgetFixture

namespace GeoLean.Carbon.R01.PostfireCarbonBudgetNegativeFixture

open GeoLean.Carbon.R01.PostfireCarbonBudget
open GeoLean.Carbon.R01.PostfireCarbonBudgetFixture

def changed : Original := ⟨"sha256:929f12f4d344efbfcfc9819e522809795da9f45ee763d299c6f0617a4bdef77f",
  (include_str "report-narrow-residual.json").toUTF8.data.toList⟩

def variant : Documents := { documents with report := changed }

#guard observe (targetSelection variant) variant = .rejected .residualMismatch
#eval observe (targetSelection variant) variant

end GeoLean.Carbon.R01.PostfireCarbonBudgetNegativeFixture
