import GeoLean.Statistics.ContinuousRankedProbabilityScore
import GeoLean.Statistics.GaussianShiftedMomentTruncation

/-!
# Gaussian reference CRPS

The observation term is a shifted Gaussian absolute moment. The
independent forecast-pair term is a centered Gaussian absolute moment
with twice the marginal variance. The corresponding Gamma-series
truncation guarantee is inherited from the shifted moment.
-/

namespace GeoLean.Statistics.GaussianCRPS

open MeasureTheory ProbabilityTheory
open ContinuousRankedProbabilityScore (score distance score_eq_energy)
open scoped NNReal

noncomputable section

theorem gaussian_product_difference_law (m : ℝ) (v : ℝ≥0) :
    ((gaussianReal m v).prod (gaussianReal m v)).map (fun xy => xy.1 - xy.2) =
      gaussianReal 0 (v + v) := by
  let F := gaussianReal m v
  have h₁ : (F.prod F).map (id ∘ Prod.fst) = F := by simp [F]
  have h₂ : (F.prod F).map ((fun x : ℝ => -x) ∘ Prod.snd) = gaussianReal (-m) v := by
    rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      gaussianReal_map_neg]
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (indepFun_prod (μ := F) (ν := F) measurable_id (show Measurable (fun x : ℝ => -x) by fun_prop))
    h₁ h₂
  simpa only [F, Pi.add_apply, Function.comp_apply, id_eq, sub_eq_add_neg, add_neg_cancel] using h

theorem score_eq_gaussian_absolute_moments (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    score (gaussianReal m v) y =
      GaussianShiftedAbsoluteMoments.moment 1 (m - y) v -
        GaussianAbsoluteMoments.moment 1 (v + v) / 2 := by
  have hF : Integrable id (gaussianReal m v) := (memLp_id_gaussianReal 1).integrable le_rfl
  have hobs : (∫ x, distance (x, y) ∂gaussianReal m v) =
      GaussianShiftedAbsoluteMoments.moment 1 (m - y) v := by
    change (∫ x : ℝ, |x - y| ∂gaussianReal m v) = _
    rw [← integral_map (f := fun z : ℝ => |z|) (by fun_prop) continuous_abs.aestronglyMeasurable,
      gaussianReal_map_sub_const, ← GaussianShiftedAbsoluteMoments.absolute_power_integral 1 one_pos]
    simp only [Real.rpow_one]
  have hpair : EnergyScore.pairExpectation distance (gaussianReal m v) (gaussianReal m v) =
      GaussianAbsoluteMoments.moment 1 (v + v) := by
    change (∫ xy : ℝ × ℝ, |xy.1 - xy.2| ∂(gaussianReal m v).prod (gaussianReal m v)) = _
    rw [← integral_map (f := fun z : ℝ => |z|) (by fun_prop) continuous_abs.aestronglyMeasurable,
      gaussian_product_difference_law, ← GaussianAbsoluteMoments.absolute_power_integral 1 one_pos]
    simp only [Real.rpow_one]
  rw [score_eq_energy _ hF, EnergyScore.score, hobs, hpair]

theorem score_truncation_enclosure (m : ℝ) (v : ℝ≥0) (y : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hv : (v : ℝ) ≤ 2)
    (hlambda : GaussianShiftedAbsoluteMoments.shiftExponent (m - y) v ≤ 1 / 2) :
    let estimate := GaussianShiftedMomentTruncation.partialMoment 1 (m - y) v n -
      GaussianAbsoluteMoments.moment 1 (v + v) / 2
    0 ≤ score (gaussianReal m v) y - estimate ∧
      score (gaussianReal m v) y - estimate ≤ 65 * (1 / 2 : ℝ) ^ (n - 2) := by
  dsimp only
  rw [score_eq_gaussian_absolute_moments, sub_sub_sub_cancel_right]
  exact GaussianShiftedMomentTruncation.small_shift_absolute_remainder
    1 one_pos (by norm_num) _ hv hlambda n hn

end

end GeoLean.Statistics.GaussianCRPS
