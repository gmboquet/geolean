import GeoLean.Statistics.Taillardat2016BetaCRPS

/-!
# Zamo and Naveau (2018), Table 1

The beta forecast law supplies the exact CRPS used in the theoretical
reference step. Table 1 cites the formula in Taillardat et al. (2016).
-/

namespace GeoLean.Statistics.ZamoNaveauBetaReference

open ContinuousRankedProbabilityScore (score)

theorem table_one_beta_reference (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (y : ℝ) :
    score (BetaLaw.law α β) y = Taillardat2016BetaCRPS.reference α β y :=
  Taillardat2016BetaCRPS.appendix_bf α β hα hβ y

end GeoLean.Statistics.ZamoNaveauBetaReference
