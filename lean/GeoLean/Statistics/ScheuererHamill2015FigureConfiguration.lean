import GeoLean.Statistics.ScheuererHamill2015Regression

/-!
# Printed examples in Scheuerer and Hamill (2015)

The configuration stated on pp. 4585–4586 removes the precipitation
predictors in Eqs. (14) and (15). Figure 5 and the Figure 6 experiment
require a dependence on the forecast mean. The intended coefficients
require a source correction or the original figure inputs.

The two five-member ensembles on p. 4585 also distinguish the divisor
in Eq. (6) from the distinct-pair divisor used by the printed example.
-/

namespace GeoLean.Statistics.ScheuererHamill2015FigureConfiguration

open ScheuererHamill2015Regression
open ScheuererHamill2015Neighborhood (meanDifference)
open ContinuousRankedProbabilityScore (distance)

theorem fitted_law_eq_at_printed_coefficients
    (a : Coefficients) (c : Climatology) (p q : Predictors)
    (h3 : a.a3 = 0) (h4 : a.a4 = 0) (h8 : a.a8 = 0)
    (hWater : p.meanWater = q.meanWater) :
    fittedLaw a c p = fittedLaw a c q := by
  simp [fittedLaw, nonlinearMean, nonlinearSpread, linearPredictor, h3, h4, h8, hWater]

noncomputable section

def firstEnsemble : Fin 5 → ℝ := ![1 / 2, 1, 3 / 2, 2, 10]

def secondEnsemble : Fin 5 → ℝ := ![0, 5 / 2, 7 / 2, 4, 5]

theorem ordered_pair_sums :
    (∑ i, ∑ j, |firstEnsemble i - firstEnsemble j|) = 80 ∧
      (∑ i, ∑ j, |secondEnsemble i - secondEnsemble j|) = 46 := by
  constructor <;> norm_num [firstEnsemble, secondEnsemble, Fin.sum_univ_succ]

theorem equation_six_example :
    meanDifference 1 (fun (_ : Unit) => 0) (fun _ => firstEnsemble) = 16 / 5 ∧
      meanDifference 1 (fun (_ : Unit) => 0) (fun _ => secondEnsemble) = 46 / 25 := by
  have hweight : NeighborhoodTaper.weight 1 (fun (_ : Unit) => 0) () = 1 := by
    simp [NeighborhoodTaper.weight, NeighborhoodTaper.raw]
  simp only [meanDifference, Finset.univ_unique, Finset.sum_singleton, hweight,
    mul_one, one_mul, Fintype.card_fin]
  rw [ordered_pair_sums.1, ordered_pair_sums.2]
  norm_num

theorem printed_example_matches_distinct_pair_divisor :
    EnergyScore.distinctPairSum distance firstEnsemble / (5 * (5 - 1)) = 4 ∧
      EnergyScore.distinctPairSum distance secondEnsemble / (5 * (5 - 1)) = 23 / 10 := by
  have hzero (x : ℝ) : distance (x, x) = 0 := by simp [distance]
  simp only [EnergyScore.empirical_pair_sum hzero, distance, ordered_pair_sums.1, ordered_pair_sums.2]
  norm_num

end

end GeoLean.Statistics.ScheuererHamill2015FigureConfiguration
