import GeoLean.Statistics.VariogramScore

/-!
# Scheuerer and Hamill (2015), the variogram score

Original DOI 10.1175/MWR-D-14-00269.1, printed pp. 1323–1324. The paper
uses all ordered pairs. The finite-ensemble expression is the exact score
for the empirical distribution, and approximates the population score
when an ensemble samples an underlying forecast law.
-/

namespace GeoLean.Statistics.ScheuererHamill2015Variogram

open MeasureTheory ProbabilityTheory
open ProperScoreComposition VariogramScore
open scoped BigOperators

noncomputable section

variable {Site : Type*} [Fintype Site]

/-- Eqs. (1), (3), (4), and the nonidentification result in Section 2. -/
theorem population_and_ensemble_score [Nonempty Site] {Member : Type*} [Fintype Member]
    (order : ℝ) (hp : 0 < order) (weight : Site × Site → ℝ)
    (hw : ∀ pair, 0 ≤ weight pair) (sample : Member → Site → ℝ) (y : Site → ℝ) :
    ProperOn (score order weight) (lawFamily order) ∧
    ¬StrictlyProperOn (score order weight) (lawFamily order) ∧
    score order weight (SquaredFeatureScore.ensemble sample) y =
      ∑ pair, weight pair * (differencePower order pair y -
        (∑ m, differencePower order pair (sample m)) / Fintype.card Member) ^ 2 := by
  refine ⟨proper order hp weight hw, not_strictly_proper order weight, ?_⟩
  simp only [score, SquaredFeatureScore.score, aggregate, SquaredFeatureScore.squared, ensemble_pair_mean]

/-- Eq. (2), with Pearson correlation defined for positive marginal spread. -/
theorem equation_2 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (x y : Ω → ℝ) (hx : MemLp x 2 P) (hy : MemLp y 2 P)
    (hsx : 0 < variance x P) (hsy : 0 < variance y P) :
    let sx := Real.sqrt (variance x P)
    let sy := Real.sqrt (variance y P)
    let r := covariance x y P / (sx * sy)
    (∫ ω, |x ω - y ω| ^ (2 : ℝ) ∂P) =
      ((∫ ω, x ω ∂P) - ∫ ω, y ω ∂P) ^ 2 + (sx ^ 2 - 2 * sx * sy * r + sy ^ 2) := by
  dsimp only
  rw [squared_difference_moment x y hx hy, Real.sq_sqrt hsx.le, Real.sq_sqrt hsy.le]
  field_simp [(Real.sqrt_pos.2 hsx).ne', (Real.sqrt_pos.2 hsy).ne']

/-- The square-root-weight coordinates on p. 1324 represent the original
weighted score without changing it. -/
theorem section_2_weighted_transform (order : ℝ) (weight : Site × Site → ℝ)
    (hw : ∀ pair, 0 ≤ weight pair) (P : Measure (Site → ℝ)) (y : Site → ℝ) :
    score order weight P y = SquaredFeatureScore.score
      (fun pair x => Real.sqrt (weight pair) * differencePower order pair x)
      (fun _ => 1) P y :=
  sqrt_weight_representation order weight hw P y

end

end GeoLean.Statistics.ScheuererHamill2015Variogram
