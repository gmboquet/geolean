import GeoLean.Statistics.Taillardat2016GammaCRPS
import GeoLean.Statistics.ScalarCRPSMomentTail

/-!
# Gamma reference for Zamo and Naveau (2018), Table 1

Table 1 lists a Gamma law and cites Möller and Scheuerer for its closed-form
score. The exact expression is bound here through the preserved printed
formula in Taillardat et al. (2016), Appendix B(e). The originally cited
thesis is not part of this source-checked proof.
-/

namespace GeoLean.Statistics.ZamoNaveauGammaReference

open GammaLaw (law)
open ContinuousRankedProbabilityScore (cdf score threshold)
open MeasureTheory Set

noncomputable section

theorem table_one_gamma_reference (p r y : ℝ) (hp : 0 < p) (hr : 0 < r) :
    score (law p r) y = Taillardat2016GammaCRPS.reference p r y :=
  Taillardat2016GammaCRPS.appendix_be p r y hp hr

/-- Upper-tail truncation error in the units of the response. -/
theorem gamma_score_cutoff_error (p r : ℝ) (hp : 0 < p) (hr : 0 < r)
    {T y : ℝ} (hT : 0 < T) (hy : y ≤ T) :
    let approximate := ∫ x in Iic T, (cdf (law p r) x - threshold y x) ^ 2
    0 ≤ score (law p r) y - approximate ∧
      score (law p r) y - approximate ≤ (p * (p + 1) / r ^ 2) ^ 2 / (3 * T ^ 3) := by
  letI := GammaLaw.probability p r hp hr
  have h := ScalarCRPSMomentTail.score_cutoff_error (law p r)
    (GammaLaw.integrable_sq p r hp hr) (fun _ hx => GammaLaw.cdf_of_nonpos p r hp hr hx.le)
    hT hy
  simpa only [GammaLaw.second_moment p r hp hr] using h

end

end GeoLean.Statistics.ZamoNaveauGammaReference
