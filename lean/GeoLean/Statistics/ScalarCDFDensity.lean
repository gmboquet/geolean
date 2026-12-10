import GeoLean.Statistics.ContinuousRankedProbabilityScore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus of a scalar CDF represented by a density

An integrable density has a continuous primitive. At a point where the
density is continuous, the primitive has that density as its derivative.
These statements apply to densities singular at other points.
-/

namespace GeoLean.Statistics.ScalarCDFDensity

open MeasureTheory Set
open ContinuousRankedProbabilityScore (cdf)

noncomputable section

private theorem integral_Iic_eq_add_intervalIntegral {p : ℝ → ℝ} (hp : Integrable p) (x : ℝ) :
    (∫ t in Iic x, p t) = (∫ t in Iic (0 : ℝ), p t) + ∫ t in 0..x, p t := by
  have hsplit {a b : ℝ} (hab : a ≤ b) :
      (∫ t in Iic b, p t) = (∫ t in Iic a, p t) + ∫ t in Ioc a b, p t := by
    have hd : Disjoint (Iic a) (Ioc a b) :=
      disjoint_left.mpr fun _ h₁ h₂ => (not_lt_of_ge h₁) h₂.1
    rw [← Iic_union_Ioc_eq_Iic hab,
      setIntegral_union hd measurableSet_Ioc hp.integrableOn hp.integrableOn]
  rcases le_total 0 x with h | h
  · rw [intervalIntegral.integral_of_le h, hsplit h]
  · rw [intervalIntegral.integral_of_ge h, hsplit h, add_neg_cancel_right]

theorem continuous_cdf (F : Measure ℝ) {p : ℝ → ℝ} (hp : Integrable p)
    (hF : ∀ x, cdf F x = ∫ t in Iic x, p t) : Continuous (cdf F) := by
  have he : cdf F = fun x => (∫ t in Iic (0 : ℝ), p t) + ∫ t in 0..x, p t :=
    funext fun x => (hF x).trans (integral_Iic_eq_add_intervalIntegral hp x)
  rw [he]
  exact continuous_const.add (hp.continuous_primitive 0)

theorem hasDerivAt_cdf (F : Measure ℝ) {p : ℝ → ℝ} (hp : Integrable p)
    (hF : ∀ x, cdf F x = ∫ t in Iic x, p t) {x : ℝ} (hx : ContinuousAt p x) :
    HasDerivAt (cdf F) (p x) x := by
  have he : cdf F = fun y => (∫ t in Iic (0 : ℝ), p t) + ∫ t in 0..y, p t :=
    funext fun y => (hF y).trans (integral_Iic_eq_add_intervalIntegral hp y)
  rw [he]
  exact (intervalIntegral.integral_hasDerivAt_right hp.intervalIntegrable
    hp.aestronglyMeasurable.stronglyMeasurableAtFilter hx).const_add _

end

end GeoLean.Statistics.ScalarCDFDensity
