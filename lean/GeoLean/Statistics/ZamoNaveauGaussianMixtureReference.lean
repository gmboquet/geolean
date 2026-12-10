import GeoLean.Statistics.GaussianMixtureCRPS

/-!
# The Gaussian-mixture row of Zamo and Naveau (2018), Table 1

The Table 1 reference uses a finite scalar predictive distribution with
positive proportions. Grimit et al., University of Washington Technical
Report 493, Section 2.1, equations (5)–(6), writes the score with the
standard normal PDF and CDF. The parameter sigma is a standard deviation.
-/

namespace GeoLean.Statistics.ZamoNaveauGaussianMixtureReference

open ContinuousRankedProbabilityScore (score)
open GaussianMixtureCRPS (law partialScore absoluteNormal)
open GaussianShiftedAbsoluteMoments (shiftExponent)
open scoped NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The closed form cited by the Gaussian-mixture row of Table 1. -/
theorem table_one_gaussian_mixture_reference (w σ : ι → ℝ≥0) (m : ι → ℝ)
    (hw : ∑ i, w i = 1) (hσ : ∀ i, 0 < σ i) (y : ℝ) :
    score (law w m (fun i => σ i ^ 2)) y =
      (∑ i, (w i : ℝ) * absoluteNormal (y - m i) (σ i ^ 2)) -
        (∑ i, ∑ j, ((w i : ℝ) * (w j : ℝ)) *
          absoluteNormal (m i - m j) (σ i ^ 2 + σ j ^ 2)) / 2 := by
  exact GaussianMixtureCRPS.score_eq_weighted_pdf_cdf w m (fun i => σ i ^ 2)
    hw (fun i => pow_ne_zero _ (hσ i).ne') y

/-- A reproducible two-component fixture using equal weights and variance 1/2. -/
theorem two_component_reference_truncation :
    let w : Bool → ℝ≥0 := fun _ => 1 / 2
    let m : Bool → ℝ := fun i => if i then 1 / 3 else -(1 / 3)
    let v : Bool → ℝ≥0 := fun _ => 1 / 2
    let error := score (law w m v) 0 - partialScore w m v 0 29;
    -(1 / 4000000 : ℝ) ≤ error ∧ error ≤ 1 / 2000000 := by
  dsimp only
  have h := GaussianMixtureCRPS.score_truncation_enclosure
    (fun _ : Bool => 1 / 2) (fun i => if i then 1 / 3 else -(1 / 3))
    (fun _ => 1 / 2) (by norm_num [Fintype.sum_bool]) 0 29 (by norm_num)
    (fun _ _ => by norm_num)
    (fun i => by cases i <;> norm_num [shiftExponent])
    (fun i j => by cases i <;> cases j <;> norm_num [shiftExponent])
  dsimp only at h
  norm_num at h ⊢
  constructor <;> linarith [h.1, h.2]

end

end GeoLean.Statistics.ZamoNaveauGaussianMixtureReference
