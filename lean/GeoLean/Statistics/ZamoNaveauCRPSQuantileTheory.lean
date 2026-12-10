import GeoLean.Statistics.ZamoNaveau2018CRPS
import GeoLean.Statistics.ProbabilityWeightedCRPS
import GeoLean.Statistics.QuantileEnsembleCRPS
import GeoLean.Statistics.LinearCDFInterpolation
import GeoLean.Statistics.GaussianCRPS

/-!
# Zamo and Naveau (2018), population PWM and quantile protocol

These results bind the population formula and the two quantile grids in
Sections 2 and 3. The expected optimum compares equal-weight ensembles
against the law that supplied the midpoint quantiles. Linear interpolation
is evaluated on a segment between two supplied distinct knots.
-/

namespace GeoLean.Statistics.ZamoNaveauCRPSQuantileTheory

open MeasureTheory Set
open ContinuousRankedProbabilityScore QuantileEnsembleCRPS
open scoped BigOperators

noncomputable section

theorem section_two_population_pwm (F : Measure ℝ) [IsProbabilityMeasure F] [NoAtoms F]
    (hF : Integrable id F) (y : ℝ) :
    score F y = (∫ x, |x - y| ∂F) + (∫ x, x ∂F) - 2 * ∫ x, x * cdf F x ∂F :=
  ProbabilityWeightedCRPS.score_eq_pwm_of_noAtoms F hF y

theorem section_three_two_midpoint_optimal (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (hF : Integrable id F) (x : Fin n → ℝ) :
    (∫ y, ZamoNaveau2018CRPS.empiricalIntegral (midpointEnsemble n F) y ∂F) ≤
      ∫ y, ZamoNaveau2018CRPS.empiricalIntegral x y ∂F := by
  have h (z : Fin n → ℝ) (y : ℝ) :
      ZamoNaveau2018CRPS.empiricalIntegral z y = score (SquaredFeatureScore.ensemble z) y := by
    simp only [ZamoNaveau2018CRPS.empiricalIntegral, score, ensemble_cdf]
  simp_rw [h]
  exact midpoint_ensemble_expected_optimal n hn F hF x

def finalRegularLevel (n : ℕ) : ℝ := ((n : ℝ) - 1 / 10) / n

def regularLevel {n : ℕ} (i : Fin n) : ℝ :=
  min (((i.val : ℝ) + 1) / n) (finalRegularLevel n)

def regularEnsemble (n : ℕ) (F : Measure ℝ) : Fin n → ℝ :=
  fun i => RealLawQuantile.quantile F (regularLevel i)

theorem regular_level_interior {n : ℕ} (i : Fin n) : 0 < regularLevel i ∧ regularLevel i < 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast i.pos
  have hn' : (0 : ℝ) < n := by linarith
  have htop₀ : 0 < finalRegularLevel n :=
    div_pos (by linarith) hn'
  have htop₁ : finalRegularLevel n < 1 := by
    apply (div_lt_iff₀ hn').2
    norm_num
  unfold regularLevel
  exact ⟨lt_min (by positivity) htop₀, (min_le_right _ _).trans_lt htop₁⟩

theorem regular_level_nonfinal {n : ℕ} (i : Fin n) (hi : i.val + 1 < n) :
    regularLevel i = ((i.val : ℝ) + 1) / n := by
  have H : (i.val : ℝ) + 2 ≤ n := by exact_mod_cast hi
  unfold regularLevel finalRegularLevel
  rw [min_eq_left (div_le_div_of_nonneg_right (by linarith) (by positivity))]

theorem regular_level_final {n : ℕ} (i : Fin n) (hi : i.val + 1 = n) :
    regularLevel i = finalRegularLevel n := by
  have H : (i.val : ℝ) + 1 = n := by exact_mod_cast hi
  unfold regularLevel finalRegularLevel
  rw [H, min_eq_right (div_le_div_of_nonneg_right (by linarith) (by positivity))]

/-- With the printed terminal adjustment the empirical CDF reaches one
at the last finite quantile, even if the true CDF is still below one. -/
theorem regular_ensemble_upper_tail (n : ℕ) (hn : 0 < n) (F : Measure ℝ) [IsProbabilityMeasure F]
    (t : ℝ) (h₀ : finalRegularLevel n ≤ cdf F t) (h₁ : cdf F t < 1) :
    cdf F t < cdf (SquaredFeatureScore.ensemble (regularEnsemble n F)) t := by
  have h (i : Fin n) : regularEnsemble n F i ≤ t := by
    unfold regularEnsemble
    apply (RealLawQuantile.quantile_le_iff F _ (regular_level_interior i).1 (regular_level_interior i).2 t).2
    rw [ProbabilityTheory.cdf_eq_real F t, ← cdf]
    exact (min_le_right _ _).trans h₀
  rw [ensemble_cdf, Fintype.card_fin]
  simp only [threshold, h, if_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [div_self (by exact_mod_cast hn.ne')]
  exact h₁

/-- This is local to a supplied pair of adjacent postprocessing knots.
The tied-value selection and the exterior CDF still have to be supplied. -/
theorem section_three_two_linear_quantile (a b left right p : ℝ) (hab : a < b) (hlevels : left < right)
    (hp : p ∈ Icc left right) :
    LinearCDFInterpolation.inverse a b left right p ∈ Icc a b ∧
      ∀ t, LinearCDFInterpolation.interpolate a b left right t = p ↔
        t = LinearCDFInterpolation.inverse a b left right p := by
  refine ⟨LinearCDFInterpolation.inverse_mem_segment a b left right p hab hlevels hp, ?_⟩
  intro t
  have he := LinearCDFInterpolation.interpolate_inverse a b left right p hab hlevels
  calc
    _ ↔ LinearCDFInterpolation.interpolate a b left right t =
        LinearCDFInterpolation.interpolate a b left right (LinearCDFInterpolation.inverse a b left right p) := by rw [he]
    _ ↔ _ := (LinearCDFInterpolation.interpolate_strictMono a b left right hab hlevels).injective.eq_iff

def protocolOneObservation : ℝ := -841427 / 10^7

def protocolOneReferenceApproximation : ℝ :=
  GaussianShiftedMomentTruncation.partialMoment 1 (0 - protocolOneObservation) 1 81 -
    GaussianAbsoluteMoments.moment 1 (1 + 1) / 2

theorem protocol_one_reference_enclosure :
    0 ≤ score (ProbabilityTheory.gaussianReal 0 1) protocolOneObservation - protocolOneReferenceApproximation ∧
      score (ProbabilityTheory.gaussianReal 0 1) protocolOneObservation - protocolOneReferenceApproximation ≤
        65 / 2^79 := by
  have h := GaussianCRPS.score_truncation_enclosure 0 1 protocolOneObservation 81 (by decide)
    (by norm_num) (by norm_num [protocolOneObservation, GaussianShiftedAbsoluteMoments.shiftExponent])
  exact ⟨h.1, h.2.trans_eq (by norm_num)⟩

end

end GeoLean.Statistics.ZamoNaveauCRPSQuantileTheory
