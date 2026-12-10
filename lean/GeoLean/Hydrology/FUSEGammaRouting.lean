import GeoLean.Dynamics.CumulativeDelayRouting
import GeoLean.Hydrology.TwoLayerWaterBalance
import GeoLean.Statistics.GammaLaw

/-!
# Gamma delay routing in FUSE

Clark et al. (2008), §4.9, Eqs. (13a)–(13b), use a dimensionless shape
and a mean delay in days. The reported experiment has shape 3. The
archived NCAR `qTimeDelay` routine uses shape 2.5, keeps a finite number
of bins and divides their weights by the retained mass. These conventions
are exposed separately. Runoff that enters a lag-zero bin can leave in
the same step, as in the archived `q_overland` routine.
-/

namespace GeoLean.Hydrology.FUSEGammaRouting

open MeasureTheory Filter
open GeoLean.Statistics.GammaLaw (law)
open GeoLean.Dynamics.CausalDiscreteConvolution (causalConvolution)
open GeoLean.Dynamics.CumulativeDelayRouting
open TwoLayerWaterBalance (Fluxes)
open scoped Topology

noncomputable section

/-- The rate is the inverse of the scale `mean / shape`. -/
def delayCDF (shape mean : ℝ) (time : ℝ) : ℝ :=
  ProbabilityTheory.cdf (law shape (shape / mean)) time

theorem delayCDF_unit_rate (shape mean time : ℝ) (ha : 0 < shape) (hm : 0 < mean) :
    delayCDF shape mean time = ProbabilityTheory.cdf (law shape 1) (time * shape / mean) := by
  have hr := div_pos ha hm
  letI := GeoLean.Statistics.GammaLaw.probability shape (shape / mean) ha hr
  letI := GeoLean.Statistics.GammaLaw.probability shape 1 ha one_pos
  unfold delayCDF
  rw [ProbabilityTheory.cdf_eq_real, ProbabilityTheory.cdf_eq_real]
  change GeoLean.Statistics.ContinuousRankedProbabilityScore.cdf (law shape (shape / mean)) time =
    GeoLean.Statistics.ContinuousRankedProbabilityScore.cdf (law shape 1) (time * shape / mean)
  rw [GeoLean.Statistics.GammaLaw.cdf_eq_unit_rate shape (shape / mean) ha hr]
  congr 1
  ring

theorem delay_mean (shape mean : ℝ) (ha : 0 < shape) (hm : 0 < mean) :
    (∫ t : ℝ, t ∂law shape (shape / mean)) = mean := by
  rw [GeoLean.Statistics.GammaLaw.first_moment shape (shape / mean) ha (div_pos ha hm)]
  field_simp

theorem delay_second_moment (shape mean : ℝ) (ha : 0 < shape) (hm : 0 < mean) :
    (∫ t : ℝ, t ^ 2 ∂law shape (shape / mean)) = mean ^ 2 * (1 + 1 / shape) := by
  rw [GeoLean.Statistics.GammaLaw.second_moment shape (shape / mean) ha (div_pos ha hm)]
  field_simp

/-- The two continuous delay laws differ even at equal positive mean.
This compares the underlying kernels before any daily binning or truncation. -/
theorem printed_law_ne_archived_uncut_law (mean : ℝ) (hm : 0 < mean) :
    law 3 (3 / mean) ≠ law (5 / 2) ((5 / 2) / mean) := by
  intro he
  have h := delay_second_moment 3 mean (by norm_num) hm
  rw [he, delay_second_moment (5 / 2) mean (by norm_num) hm] at h
  norm_num at h
  nlinarith [sq_pos_of_pos hm]

def cumulative (shape mean step : ℝ) (lag : ℕ) : ℝ :=
  delayCDF shape mean ((lag : ℝ) * step)

theorem cumulative_zero (shape mean step : ℝ) (ha : 0 < shape) (hm : 0 < mean) :
    cumulative shape mean step 0 = 0 := by
  have hr := div_pos ha hm
  letI := GeoLean.Statistics.GammaLaw.probability shape (shape / mean) ha hr
  simp only [cumulative, Nat.cast_zero, zero_mul, delayCDF, ProbabilityTheory.cdf_eq_real]
  exact GeoLean.Statistics.GammaLaw.cdf_of_nonpos shape (shape / mean) ha hr le_rfl

theorem cumulative_pos (shape mean step : ℝ) (ha : 0 < shape) (hm : 0 < mean) (hs : 0 < step)
    {lag : ℕ} (hj : 0 < lag) : 0 < cumulative shape mean step lag := by
  have hr := div_pos ha hm
  letI := GeoLean.Statistics.GammaLaw.probability shape (shape / mean) ha hr
  rw [cumulative, delayCDF, ProbabilityTheory.cdf_eq_real]
  exact GeoLean.Statistics.GammaLaw.cdf_pos shape (shape / mean) ha hr
    (mul_pos (Nat.cast_pos.mpr hj) hs)

theorem cumulative_mono (shape mean step : ℝ) (hs : 0 ≤ step) :
    Monotone (cumulative shape mean step) := by
  intro m n hmn
  exact ProbabilityTheory.monotone_cdf (law shape (shape / mean))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn) hs)

theorem cumulative_le_one (shape mean step : ℝ) (lag : ℕ) :
    cumulative shape mean step lag ≤ 1 := ProbabilityTheory.cdf_le_one _ _

theorem binWeight_tendsto_total_one (shape mean step : ℝ) (ha : 0 < shape) (hm : 0 < mean)
    (hs : 0 < step) :
    Tendsto (fun n => ∑ j ∈ Finset.range n, binWeight (cumulative shape mean step) j)
      atTop (𝓝 1) := by
  simp_rw [sum_binWeight, cumulative_zero shape mean step ha hm, sub_zero]
  exact (ProbabilityTheory.tendsto_cdf_atTop (law shape (shape / mean))).comp
    ((tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).atTop_mul_const hs)

/-- The one-day CDF whose adjacent differences give Clark's published bins. -/
def printedCumulative (mean : ℝ) : ℕ → ℝ := cumulative 3 mean 1

/-- Real arithmetic model of the archived NCAR gamma weights at a given cutoff. -/
def archivedCumulative (mean step : ℝ) (cutoff : ℕ) : ℕ → ℝ :=
  normalizedCutoff (cumulative (5 / 2) mean step) cutoff

theorem archived_weights_normalized (mean step : ℝ) (cutoff : ℕ)
    (hm : 0 < mean) (hs : 0 < step) (hc : 0 < cutoff) :
    ∑ j ∈ Finset.range cutoff, binWeight (archivedCumulative mean step cutoff) j = 1 :=
  normalizedCutoff_bins_sum _ _ (cumulative_zero _ _ _ (by norm_num) hm)
    (cumulative_pos _ _ _ (by norm_num) hm hs hc)

/-- At an accepted exact cutoff, truncation and renormalization change
cumulative outlet delivery by at most one percent of total absolute input.
This compares the same shape before and after truncation. -/
theorem archived_cumulative_outlet_error {n : ℕ} (input : Fin n → ℝ) (mean step : ℝ)
    (cutoff steps : ℕ) (hm : 0 < mean) (hs : 0 < step)
    (haccept : (99 / 100 : ℝ) ≤ cumulative (5 / 2) mean step cutoff) :
    |released input (archivedCumulative mean step cutoff) steps -
      released input (cumulative (5 / 2) mean step) steps| ≤
      (∑ k : Fin n, |input k|) / 100 := by
  have hp : 0 < cumulative (5 / 2) mean step cutoff := lt_of_lt_of_le (by norm_num) haccept
  have hf := released_normalizedCutoff_error input (cumulative (5 / 2) mean step) cutoff steps
    (cumulative_mono _ _ _ hs.le) (cumulative_zero _ _ _ (by norm_num) hm) hp
    (cumulative_le_one _ _ _)
  apply hf.trans
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Allow an error bound in the CDF value used for the archived acceptance
check. This still bounds truncation of the exact CDF at the returned cutoff. -/
theorem measured_cutoff_cumulative_outlet_error {n : ℕ} (input : Fin n → ℝ)
    (mean step observedMass error : ℝ) (cutoff steps : ℕ) (hm : 0 < mean) (hs : 0 < step)
    (haccept : (99 / 100 : ℝ) ≤ observedMass) (he : error < 99 / 100)
    (hobserved : |observedMass - cumulative (5 / 2) mean step cutoff| ≤ error) :
    |released input (archivedCumulative mean step cutoff) steps -
      released input (cumulative (5 / 2) mean step) steps| ≤
      (∑ k : Fin n, |input k|) * (1 / 100 + error) := by
  have hl := le_trans (le_abs_self _) hobserved
  have hp : 0 < cumulative (5 / 2) mean step cutoff := by linarith
  refine (released_normalizedCutoff_error input (cumulative (5 / 2) mean step) cutoff steps
    (cumulative_mono _ _ _ hs.le) (cumulative_zero _ _ _ (by norm_num) hm) hp
    (cumulative_le_one _ _ _)).trans ?_
  exact mul_le_mul_of_nonneg_left (by linarith) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- Exact combined soil and routing inventory. Each flux record is a
rate over one step. The in-transit inventory starts empty. -/
theorem routed_column_balance {n : ℕ} (flux : Fin n → Fluxes) (step : ℝ)
    (cdf : ℕ → ℝ) (h₀ : cdf 0 = 0) :
    let runoff := fun t => step * (flux t).unroutedRunoff
    (∑ t : Fin n, step * ((flux t).upperRate + (flux t).lowerRate)) +
      (∑ t : Fin n, step * (flux t).evaporation) +
      ((∑ t : Fin n, causalConvolution runoff (binWeight cdf) t) + pending runoff cdf n) =
      ∑ t : Fin n, step * (flux t).precipitation := by
  dsimp only
  rw [total_outlet_add_pending _ cdf h₀, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [← mul_add, ← mul_add, add_assoc ((flux t).upperRate + (flux t).lowerRate),
    (flux t).storageRate_balance]

/-- Clark §4.9, composed with the two-layer balance and one-day aggregation. -/
theorem printed_routed_column_balance {n : ℕ} (flux : Fin n → Fluxes) (mean : ℝ) (hm : 0 < mean) :
    let runoff := fun t => (flux t).unroutedRunoff
    (∑ t : Fin n, ((flux t).upperRate + (flux t).lowerRate)) +
      (∑ t : Fin n, (flux t).evaporation) +
      ((∑ t : Fin n, causalConvolution runoff (binWeight (printedCumulative mean)) t) +
        pending runoff (printedCumulative mean) n) = ∑ t : Fin n, (flux t).precipitation := by
  simpa only [one_mul] using routed_column_balance flux 1 (printedCumulative mean)
    (cumulative_zero 3 mean 1 (by norm_num) hm)

/-- Lane et al. (2019), Table 2 and §3.1. Every one of the four model
structures meets the same outlet ledger when its input uses Clark's
printed gamma law. The index carries the paper's four model choices. -/
theorem lane_daily_routed_column_balance {n : ℕ} (flux : Fin 4 → Fin n → Fluxes)
    (mean : Fin 4 → ℝ) (hmean : ∀ model, mean model ∈ Set.Icc (1 / 100 : ℝ) 7) (model : Fin 4) :
    let runoff := fun t => (flux model t).unroutedRunoff
    (∑ t : Fin n, ((flux model t).upperRate + (flux model t).lowerRate)) +
      (∑ t : Fin n, (flux model t).evaporation) +
      ((∑ t : Fin n, causalConvolution runoff (binWeight (printedCumulative (mean model))) t) +
        pending runoff (printedCumulative (mean model)) n) =
      ∑ t : Fin n, (flux model t).precipitation :=
  printed_routed_column_balance (flux model) (mean model)
    (lt_of_lt_of_le (by norm_num) (hmean model).1)

end

end GeoLean.Hydrology.FUSEGammaRouting
