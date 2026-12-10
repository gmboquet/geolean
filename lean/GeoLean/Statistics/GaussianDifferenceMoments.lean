import GeoLean.Statistics.GaussianAbsoluteMoments
import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# Moments of a pairwise difference under a finite Gaussian field

The difference of two coordinates has a real Gaussian law. When the
two coordinates have the same mean, its powered absolute moments are
given by the centered Gaussian formula, including coincident sites.
-/

namespace GeoLean.Statistics.GaussianDifferenceMoments

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section

variable {Site : Type*} [Fintype Site]

omit [Fintype Site] in
def difference (i j : Site) : (Site → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i : (Site → ℝ) →L[ℝ] ℝ) - ContinuousLinearMap.proj j

omit [Fintype Site] in
theorem difference_apply (i j : Site) (y : Site → ℝ) :
    difference i j y = y i - y j := rfl

def differenceVariance (P : Measure (Site → ℝ)) (i j : Site) : ℝ :=
  variance (fun y => y i) P + variance (fun y => y j) P -
    2 * covariance (fun y => y i) (fun y => y j) P

theorem difference_variance (P : Measure (Site → ℝ)) [IsGaussian P] (i j : Site) :
    variance (difference i j) P = differenceVariance P i j := by
  have hi : MemLp (fun y => y i) 2 P :=
    IsGaussian.memLp_dual P (ContinuousLinearMap.proj i : (Site → ℝ) →L[ℝ] ℝ) 2 (by norm_num)
  have hj : MemLp (fun y => y j) 2 P :=
    IsGaussian.memLp_dual P (ContinuousLinearMap.proj j : (Site → ℝ) →L[ℝ] ℝ) 2 (by norm_num)
  rw [show (difference i j : (Site → ℝ) → ℝ) = (fun y => y i - y j) from
    funext (difference_apply i j)]
  exact (variance_sub hi hj).trans (by unfold differenceVariance; ring)

theorem differenceVariance_nonnegative (P : Measure (Site → ℝ)) [IsGaussian P] (i j : Site) :
    0 ≤ differenceVariance P i j := by
  rw [← difference_variance]
  exact variance_nonneg _ _

theorem difference_law (P : Measure (Site → ℝ)) [IsGaussian P] (i j : Site) :
    P.map (difference i j) =
      gaussianReal ((∫ y, y i ∂P) - ∫ y, y j ∂P) (differenceVariance P i j).toNNReal := by
  rw [IsGaussian.map_eq_gaussianReal (difference i j), difference_variance]
  have hi : Integrable (fun y => y i) P :=
    IsGaussian.integrable_dual P (ContinuousLinearMap.proj i : (Site → ℝ) →L[ℝ] ℝ)
  have hj : Integrable (fun y => y j) P :=
    IsGaussian.integrable_dual P (ContinuousLinearMap.proj j : (Site → ℝ) →L[ℝ] ℝ)
  simp_rw [difference_apply]
  rw [integral_sub hi hj]

theorem absolute_difference_moments (P : Measure (Site → ℝ)) [IsGaussian P] (i j : Site)
    (hm : (∫ y, y i ∂P) = ∫ y, y j ∂P) (p : ℝ) (hp : 0 < p) :
    let v := (differenceVariance P i j).toNNReal
    (∫ y, |y i - y j| ^ p ∂P) = GaussianAbsoluteMoments.moment p v ∧
    variance (fun y => |y i - y j| ^ p) P =
      GaussianAbsoluteMoments.moment (2 * p) v - (GaussianAbsoluteMoments.moment p v)^2 := by
  let δ := difference i j
  let ν := (differenceVariance P i j).toNNReal
  have hlaw : P.map δ = gaussianReal 0 ν := by rw [difference_law, hm, sub_self]
  have hmδ : AEMeasurable δ P := δ.continuous.measurable.aemeasurable
  have hc : Continuous (fun z : ℝ => |z| ^ p) := continuous_abs.rpow_const fun _ => Or.inr hp.le
  constructor
  · simp_rw [← difference_apply]
    rw [← integral_map hmδ hc.aestronglyMeasurable, hlaw]
    exact GaussianAbsoluteMoments.absolute_power_integral p hp ν
  · have h := variance_map (μ := P) (Y := δ) (X := fun z : ℝ => |z| ^ p)
      hc.measurable.aemeasurable hmδ
    rw [hlaw, GaussianAbsoluteMoments.variance_absolute_power p hp] at h
    simpa only [Function.comp_def, δ, difference_apply] using h.symm

end

end GeoLean.Statistics.GaussianDifferenceMoments
