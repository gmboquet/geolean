import GeoLean.Statistics.GaussianDifferenceMoments
import GeoLean.Statistics.GaussianShiftedAbsoluteMoments
import GeoLean.Statistics.VariogramScore

/-!
# Powered difference moments of a Gaussian field with unequal means

A coordinate contrast has a scalar Gaussian law. Its powered absolute
mean and variance depend on the contrast of coordinate means and on
the covariance-adjusted variance. These moments determine the expected
gap between two Gaussian forecasts under the variogram score.
-/

namespace GeoLean.Statistics.GaussianShiftedDifferenceMoments

open MeasureTheory ProbabilityTheory GaussianDifferenceMoments
open scoped BigOperators ENNReal

noncomputable section

variable {Site : Type*} [Fintype Site]

theorem gaussian_lawFamily (P : Measure (Site → ℝ)) [IsGaussian P] (p : ℝ) :
    P ∈ VariogramScore.lawFamily p :=
  ⟨inferInstance, fun i => IsGaussian.memLp_dual P
    (ContinuousLinearMap.proj i : (Site → ℝ) →L[ℝ] ℝ) _ ENNReal.ofReal_ne_top⟩

def pairMoment (p : ℝ) (P : Measure (Site → ℝ)) (ij : Site × Site) : ℝ :=
  GaussianShiftedAbsoluteMoments.moment p
    ((∫ y, y ij.1 ∂P) - ∫ y, y ij.2 ∂P) (differenceVariance P ij.1 ij.2).toNNReal

theorem power_mean (p : ℝ) (hp : 0 < p) (P : Measure (Site → ℝ)) [IsGaussian P]
    (ij : Site × Site) :
    (∫ y, VariogramScore.differencePower p ij y ∂P) = pairMoment p P ij := by
  have hδ : AEMeasurable (difference ij.1 ij.2) P :=
    (difference ij.1 ij.2).continuous.measurable.aemeasurable
  have hmeas : Measurable (fun x : ℝ => |x| ^ p) := continuous_abs.measurable.pow_const _
  simpa only [pairMoment, VariogramScore.differencePower, difference_apply] using
    calc
      (∫ y, |difference ij.1 ij.2 y| ^ p ∂P) =
          ∫ x : ℝ, |x| ^ p ∂P.map (difference ij.1 ij.2) :=
        (integral_map hδ hmeas.aestronglyMeasurable).symm
      _ = _ := by rw [difference_law, GaussianShiftedAbsoluteMoments.absolute_power_integral p hp]

theorem power_variance (p : ℝ) (hp : 0 < p) (P : Measure (Site → ℝ)) [IsGaussian P]
    (ij : Site × Site) :
    variance (VariogramScore.differencePower p ij) P =
      pairMoment (2 * p) P ij - (pairMoment p P ij)^2 := by
  have hδ : AEMeasurable (difference ij.1 ij.2) P :=
    (difference ij.1 ij.2).continuous.measurable.aemeasurable
  have hmeas : Measurable (fun x : ℝ => |x| ^ p) := continuous_abs.measurable.pow_const _
  have h := variance_map (μ := P) (Y := difference ij.1 ij.2) (X := fun x : ℝ => |x| ^ p)
    hmeas.aemeasurable hδ
  rw [difference_law, GaussianShiftedAbsoluteMoments.variance_absolute_power p hp] at h
  simpa only [pairMoment, Function.comp_def, VariogramScore.differencePower, difference_apply] using h.symm

theorem expected_gap (p : ℝ) (hp : 0 < p) (weight : Site × Site → ℝ)
    (F G : Measure (Site → ℝ)) [IsGaussian F] [IsGaussian G] :
    (∫ y, VariogramScore.score p weight F y ∂G) -
      (∫ y, VariogramScore.score p weight G y ∂G) =
      ∑ ij, weight ij * (pairMoment p G ij - pairMoment p F ij)^2 := by
  rw [VariogramScore.expected_gap p hp weight F G (gaussian_lawFamily G p)]
  simp_rw [power_mean p hp]

theorem expected_population_score (p : ℝ) (hp : 0 < p) (weight : Site × Site → ℝ)
    (F G : Measure (Site → ℝ)) [IsGaussian F] [IsGaussian G] :
    (∫ y, VariogramScore.score p weight F y ∂G) =
      ∑ ij, weight ij * (pairMoment (2 * p) G ij - (pairMoment p G ij)^2 +
        (pairMoment p G ij - pairMoment p F ij)^2) := by
  have hG (ij : Site × Site) :=
    VariogramScore.pair_memLp p hp (gaussian_lawFamily G p) ij
  rw [VariogramScore.score, SquaredFeatureScore.score,
    ProperScoreComposition.expected_aggregate _ _ F G
      (fun ij => SquaredFeatureScore.integrable_squared _ F G (hG ij))]
  refine Finset.sum_congr rfl fun ij _ => ?_
  rw [SquaredFeatureScore.expected_squared _ F G (hG ij), power_variance p hp,
    power_mean p hp, power_mean p hp]

theorem squared_difference_moment (P : Measure (Site → ℝ)) [IsGaussian P] (ij : Site × Site) :
    (∫ y, VariogramScore.differencePower 2 ij y ∂P) =
      ((∫ y, y ij.1 ∂P) - ∫ y, y ij.2 ∂P)^2 + differenceVariance P ij.1 ij.2 := by
  have h (i : Site) : MemLp (fun y => y i) 2 P :=
    IsGaussian.memLp_dual P (ContinuousLinearMap.proj i : (Site → ℝ) →L[ℝ] ℝ) 2 (by norm_num)
  change (∫ y, |y ij.1 - y ij.2| ^ (2 : ℝ) ∂P) = _
  rw [VariogramScore.squared_difference_moment _ _ (h _) (h _)]
  unfold differenceVariance
  ring

omit [Fintype Site] in
theorem difference_variance_of_covariance (P : Measure (Site → ℝ)) [IsGaussian P]
    (C : Matrix Site Site ℝ)
    (hC : ∀ i j, covariance (fun y => y i) (fun y => y j) P = C i j) (i j : Site) :
    differenceVariance P i j = C i i + C j j - 2 * C i j := by
  have h (k : Site) : covariance (fun y => y k) (fun y => y k) P = variance (fun y => y k) P :=
    covariance_self (measurable_pi_apply k).aemeasurable
  rw [differenceVariance, ← h i, ← h j, hC, hC, hC]

end

end GeoLean.Statistics.GaussianShiftedDifferenceMoments
