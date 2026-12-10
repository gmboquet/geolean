import GeoLean.Statistics.QuadraticPulseOverlap
import GeoLean.Statistics.PoissonCompoundMoments

/-!
# The compact-pulse experiment in Scheuerer and Hamill (2015)

Printed p. 1328, Eq. (6). The Poisson count has mean eight, the
conditionally independent centers are uniform on [0,16], and observation
sites in [1,15] see the full local pulse. The first and mixed moments below
are the conditional-count expansion of this model.
-/

namespace GeoLean.Statistics.ScheuererHamillShotNoise

open MeasureTheory ProbabilityTheory Function Set
open QuadraticPulseOverlap PoissonCompoundMoments
open scoped NNReal

noncomputable section

def amplitude : ℝ := Real.sqrt (15 / 8)

def mark (site center : ℝ) : ℝ := amplitude * pulse (center - site)

def markMean (site : ℝ) : ℝ := (∫ center in (0 : ℝ)..16, mark site center) / 16

def markProduct (left right : ℝ) : ℝ :=
  (∫ center in (0 : ℝ)..16, mark left center * mark right center) / 16

def mean (site : ℝ) : ℝ :=
  ∑' n : ℕ, poissonPMFReal 8 n * ((n : ℝ) * markMean site)

def mixedMoment (left right : ℝ) : ℝ :=
  ∑' n : ℕ, poissonPMFReal 8 n *
    ((n : ℝ) * markProduct left right + (n : ℝ) * ((n : ℝ) - 1) *
      (markMean left * markMean right))

def covariance (left right : ℝ) : ℝ :=
  mixedMoment left right - mean left * mean right

def printedCorrelation (lag : ℝ) : ℝ :=
  (1 + 3 * lag / 2 + lag ^ 2 / 4) * (max 0 (1 - lag / 2)) ^ 3

theorem interior_mark_mean (site : ℝ) (hlo : 1 ≤ site) (hhi : site ≤ 15) :
    markMean site = amplitude / 12 := by
  have hs : support pulse ⊆ Ioc ((0 : ℝ) - site) (16 - site) :=
    fun _ hx => ⟨by linarith [(support_pulse hx).1], by linarith [(support_pulse hx).2]⟩
  rw [markMean, show mark site = (fun center => amplitude * pulse (center - site)) from rfl,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_eq_integral_of_support_subset hs, integral_pulse]
  ring

theorem interior_mark_product (left right : ℝ)
    (hlo : 1 ≤ left) (hhi : left ≤ 15) (horder : left ≤ right) :
    markProduct left right = amplitude ^ 2 * printedCorrelation (right - left) / 15 := by
  let lag := right - left
  let overlap : ℝ → ℝ := fun x => pulse x * pulse (x - lag)
  have hs : support overlap ⊆ Ioc ((0 : ℝ) - left) (16 - left) := by
    intro x hx
    have h := support_pulse (a := x) (mem_support.2 ((mul_ne_zero_iff.mp (mem_support.1 hx)).1))
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have integrand : (fun center => mark left center * mark right center) =
      fun center => amplitude ^ 2 * overlap (center - left) := by
    funext center
    unfold mark overlap lag
    rw [show center - left - (right - left) = center - right by ring]
    ring
  rw [markProduct, integrand, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right,
    intervalIntegral.integral_eq_integral_of_support_subset hs]
  unfold overlap
  rw [overlap_nonnegative_lag lag (sub_nonneg.2 horder), printedCorrelation]
  dsimp only [lag]
  ring

/-- Eq. (6) gives a mean of square root of 5/6 at every interior site. -/
theorem equation_6_mean (site : ℝ) (hlo : 1 ≤ site) (hhi : site ≤ 15) :
    mean site = Real.sqrt (5 / 6) := by
  rw [mean, mixture_mean, interior_mark_mean site hlo hhi, amplitude]
  change (8 : ℝ) * (Real.sqrt (15 / 8) / 12) = _
  have hs' : (Real.sqrt (15 / 8)) ^ 2 = (15 / 8 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ (8 : ℝ) * (Real.sqrt (15 / 8) / 12) := by positivity
  rw [← Real.sqrt_sq hnonneg]
  congr 1
  nlinarith

/-- Eq. (6) and the printed prose mean differ. The proof keeps the model
and verifies the discrepancy without changing the Poisson rate or scale. -/
theorem printed_mean_discrepancy (site : ℝ) (hlo : 1 ≤ site) (hhi : site ≤ 15) :
    mean site < Real.sqrt (5 / 3) := by
  rw [equation_6_mean site hlo hhi]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem equation_6_covariance (left right : ℝ)
    (hlo : 1 ≤ left) (hhi : left ≤ 15) (horder : left ≤ right) :
    covariance left right = printedCorrelation (right - left) := by
  rw [covariance, mixedMoment, mean, mean, mixture_covariance,
    interior_mark_product left right hlo hhi horder, amplitude, Real.sq_sqrt (by norm_num)]
  norm_num
  ring

theorem equation_6_variance (site : ℝ) (hlo : 1 ≤ site) (hhi : site ≤ 15) :
    covariance site site = 1 := by
  rw [equation_6_covariance site site hlo hhi le_rfl, sub_self]
  norm_num [printedCorrelation]

theorem covariance_symmetric (left right : ℝ) : covariance left right = covariance right left := by
  have hm : markProduct left right = markProduct right left := by
    unfold markProduct
    simp_rw [mul_comm (mark left _) (mark right _)]
  unfold covariance mixedMoment
  simp only [hm, mul_comm (mean left) (mean right), mul_comm (markMean left) (markMean right)]

theorem equation_6_all_sites (left right : ℝ)
    (hl : left ∈ Icc (1 : ℝ) 15) (hr : right ∈ Icc (1 : ℝ) 15) :
    covariance left right = printedCorrelation |right - left| := by
  rcases le_total left right with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h), equation_6_covariance left right hl.1 hl.2 h]
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub, covariance_symmetric left right,
      equation_6_covariance right left hr.1 hr.2 h]

end

end GeoLean.Statistics.ScheuererHamillShotNoise
