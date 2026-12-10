import GeoLean.Statistics.FiniteMeasureMixture
import GeoLean.Statistics.GaussianCRPS
import GeoLean.Statistics.GaussianTruncatedMoments

/-!
# CRPS of a finite Gaussian mixture

The observation term uses one draw from the mixture. The energy term
uses two independent draws, so its ordered component pairs carry the
product weights. Their Gaussian difference has the sum of variances.
-/

namespace GeoLean.Statistics.GaussianMixtureCRPS

open MeasureTheory
open ProbabilityTheory hiding cdf
open ContinuousRankedProbabilityScore (cdf score distance score_eq_energy integrable_distance
  integrable_distance_observation)
open GaussianShiftedAbsoluteMoments (moment shiftExponent)
open GaussianShiftedMomentTruncation (partialMoment small_shift_absolute_remainder)
open scoped NNReal

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- A finite predictive mixture parameterized by component variances. -/
def law (w : ι → ℝ≥0) (m : ι → ℝ) (v : ι → ℝ≥0) : Measure ℝ :=
  FiniteMeasureMixture.mixture w (fun i => gaussianReal (m i) (v i))

theorem gaussian_cross_difference_law (m n : ℝ) (v u : ℝ≥0) :
    ((gaussianReal m v).prod (gaussianReal n u)).map (fun p => p.1 - p.2) =
      gaussianReal (m - n) (v + u) := by
  let F := gaussianReal m v
  let G := gaussianReal n u
  have h₁ : (F.prod G).map (id ∘ Prod.fst) = F := by simp [F, G]
  have h₂ : (F.prod G).map ((fun x : ℝ => -x) ∘ Prod.snd) = gaussianReal (-n) u := by
    rw [← Measure.map_map (by fun_prop) measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
      gaussianReal_map_neg]
  have h := gaussianReal_add_gaussianReal_of_indepFun
    (indepFun_prod (μ := F) (ν := G) measurable_id (show Measurable (fun x : ℝ => -x) by fun_prop))
    h₁ h₂
  simpa only [F, G, Pi.add_apply, Function.comp_apply, id_eq, sub_eq_add_neg] using h

theorem gaussian_observation_moment (m : ℝ) (v : ℝ≥0) (y : ℝ) :
    (∫ x, distance (x, y) ∂gaussianReal m v) = moment 1 (m - y) v := by
  change (∫ x : ℝ, |x - y| ∂gaussianReal m v) = _
  rw [← integral_map (f := fun z : ℝ => |z|) (by fun_prop) continuous_abs.aestronglyMeasurable,
    gaussianReal_map_sub_const, ← GaussianShiftedAbsoluteMoments.absolute_power_integral 1 one_pos]
  simp only [Real.rpow_one]

theorem gaussian_pair_moment (m n : ℝ) (v u : ℝ≥0) :
    (∫ p, distance p ∂(gaussianReal m v).prod (gaussianReal n u)) = moment 1 (m - n) (v + u) := by
  change (∫ p : ℝ × ℝ, |p.1 - p.2| ∂(gaussianReal m v).prod (gaussianReal n u)) = _
  rw [← integral_map (f := fun z : ℝ => |z|) (by fun_prop) continuous_abs.aestronglyMeasurable,
    gaussian_cross_difference_law, ← GaussianShiftedAbsoluteMoments.absolute_power_integral 1 one_pos]
  simp only [Real.rpow_one]

theorem score_eq_weighted_moments (w : ι → ℝ≥0) (m : ι → ℝ) (v : ι → ℝ≥0)
    (hw : ∑ i, w i = 1) (y : ℝ) :
    score (law w m v) y =
      (∑ i, (w i : ℝ) * moment 1 (m i - y) (v i)) -
        (∑ i, ∑ j, ((w i : ℝ) * (w j : ℝ)) * moment 1 (m i - m j) (v i + v j)) / 2 := by
  let F : ι → Measure ℝ := fun i => gaussianReal (m i) (v i)
  have hF (i : ι) : Integrable id (F i) := (memLp_id_gaussianReal 1).integrable le_rfl
  letI : ∀ i, IsProbabilityMeasure (F i) := fun _ => inferInstanceAs (IsProbabilityMeasure (gaussianReal _ _))
  change score (FiniteMeasureMixture.mixture w F) y = _
  letI := FiniteMeasureMixture.isProbability w F hw
  rw [score_eq_energy _ (FiniteMeasureMixture.integrable w F hF), EnergyScore.score, EnergyScore.pairExpectation]
  rw [FiniteMeasureMixture.integral_eq w F (fun i => integrable_distance_observation (hF i) y),
    FiniteMeasureMixture.integral_prod_eq w w F F (fun i j => integrable_distance (hF i) (hF j))]
  simp only [F, gaussian_observation_moment, gaussian_pair_moment]

/-- Absolute first moment in terms of the standard normal PDF and CDF for positive variance. -/
def absoluteNormal (m : ℝ) (v : ℝ≥0) : ℝ :=
  2 * √(v : ℝ) * gaussianPDFReal 0 1 (m / √(v : ℝ)) +
    m * (2 * cdf (gaussianReal 0 1) (m / √(v : ℝ)) - 1)

theorem score_eq_weighted_pdf_cdf (w : ι → ℝ≥0) (m : ι → ℝ) (v : ι → ℝ≥0)
    (hw : ∑ i, w i = 1) (hv : ∀ i, v i ≠ 0) (y : ℝ) :
    score (law w m v) y =
      (∑ i, (w i : ℝ) * absoluteNormal (y - m i) (v i)) -
        (∑ i, ∑ j, ((w i : ℝ) * (w j : ℝ)) *
          absoluteNormal (m i - m j) (v i + v j)) / 2 := by
  rw [score_eq_weighted_moments _ _ _ hw]
  have hvv (i j : ι) : v i + v j ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg (pos_iff_ne_zero.mpr (hv i)) (zero_le _))
  have hobs (i : ι) : moment 1 (m i - y) (v i) = absoluteNormal (y - m i) (v i) := by
    rw [← GaussianTruncatedMoments.absolute_first_moment_even, neg_sub]
    exact GaussianTruncatedMoments.absolute_first_moment_eq_standard _ _ (hv i)
  have hpair (i j : ι) : moment 1 (m i - m j) (v i + v j) =
      absoluteNormal (m i - m j) (v i + v j) :=
    GaussianTruncatedMoments.absolute_first_moment_eq_standard _ _ (hvv i j)
  simp only [hobs, hpair]

/-- Use the same number of terms in each Gaussian absolute moment. -/
def partialScore (w : ι → ℝ≥0) (m : ι → ℝ) (v : ι → ℝ≥0) (y : ℝ) (n : ℕ) : ℝ :=
  (∑ i, (w i : ℝ) * partialMoment 1 (m i - y) (v i) n) -
    (∑ i, ∑ j, ((w i : ℝ) * (w j : ℝ)) * partialMoment 1 (m i - m j) (v i + v j) n) / 2

private theorem weighted_remainders {a b : ι → ℝ} (w : ι → ℝ≥0)
    (hw : ∑ i, (w i : ℝ) = 1) (B : ℝ) (h : ∀ i, 0 ≤ a i - b i ∧ a i - b i ≤ B) :
    0 ≤ (∑ i, (w i : ℝ) * a i) - (∑ i, (w i : ℝ) * b i) ∧
      (∑ i, (w i : ℝ) * a i) - (∑ i, (w i : ℝ) * b i) ≤ B := by
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  refine ⟨Finset.sum_nonneg (fun i _ => mul_nonneg (w i).coe_nonneg (h i).1), ?_⟩
  calc
    _ ≤ ∑ i, (w i : ℝ) * B :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i).2 (w i).coe_nonneg
    _ = B := by rw [← Finset.sum_mul, hw, one_mul]

/-- Truncating the two positive weighted sums gives an asymmetric enclosure for their difference. -/
theorem score_truncation_enclosure (w : ι → ℝ≥0) (m : ι → ℝ) (v : ι → ℝ≥0)
    (hw : ∑ i, w i = 1) (y : ℝ) (n : ℕ) (hn : 2 ≤ n)
    (hvariance : ∀ i j, ((v i + v j : ℝ≥0) : ℝ) ≤ 2)
    (hobs : ∀ i, shiftExponent (m i - y) (v i) ≤ 1 / 2)
    (hpair : ∀ i j, shiftExponent (m i - m j) (v i + v j) ≤ 1 / 2) :
    let B := 65 * (1 / 2 : ℝ) ^ (n - 2);
    -(B / 2) ≤ score (law w m v) y - partialScore w m v y n ∧
      score (law w m v) y - partialScore w m v y n ≤ B := by
  let B := 65 * (1 / 2 : ℝ) ^ (n - 2)
  have hw' : ∑ i, (w i : ℝ) = 1 := by exact_mod_cast hw
  have hv (i : ι) : (v i : ℝ) ≤ 2 := by
    have h := hvariance i i
    push_cast at h
    linarith [(v i).coe_nonneg]
  have Hobs := weighted_remainders w hw' B
    (fun i => small_shift_absolute_remainder 1 one_pos (by norm_num) _ (hv i) (hobs i) n hn)
  let wp : ι × ι → ℝ≥0 := fun p => w p.1 * w p.2
  have hwp : ∑ p, (wp p : ℝ) = 1 := by
    simp only [Fintype.sum_prod_type, wp, NNReal.coe_mul, ← Finset.mul_sum, hw', mul_one]
  have Hpair := weighted_remainders wp hwp B (fun p => small_shift_absolute_remainder
    1 one_pos (by norm_num) _ (hvariance p.1 p.2) (hpair p.1 p.2) n hn)
  simp only [Fintype.sum_prod_type, wp, NNReal.coe_mul] at Hpair
  dsimp only
  rw [score_eq_weighted_moments _ _ _ hw, partialScore]
  constructor <;> linarith [Hobs.1, Hobs.2, Hpair.1, Hpair.2]

end

end GeoLean.Statistics.GaussianMixtureCRPS
