import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Ogata (1988), AI256: compensator algebra for residual time

This module formalizes only the deterministic part of Eq. (25) -> Eq. (26),
on journal pp. 19-20 (PDF pp. 12-13).  It does not assert Papangelou's random
time-change theorem.  The interval-integrability hypotheses are explicit;
neither stationarity nor ergodicity is assumed.
-/

namespace GeoLean.Statistics.Ogata1988AI256Compensator

open MeasureTheory Set

noncomputable section

/-- The compensator coordinate in Ogata's Eq. (25), normalized to use the
integration dummy `u`: `Λ(t) = ∫ u in 0..t, λ u`. -/
def compensator (intensity : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in 0..t, intensity u

/-- The transformed occurrence coordinate `τ = Λ(t)`. -/
def transformedTime (intensity : ℝ → ℝ) (t : ℝ) : ℝ :=
  compensator intensity t

/-- The gap between successive transformed occurrence coordinates.  Index `k`
corresponds to the source's pair `(k, k+1)` after zero-based reindexing. -/
def transformedGap (intensity : ℝ → ℝ) (eventTime : ℕ → ℝ) (k : ℕ) : ℝ :=
  transformedTime intensity (eventTime (k + 1)) -
    transformedTime intensity (eventTime k)

@[simp] theorem compensator_zero (intensity : ℝ → ℝ) : compensator intensity 0 = 0 := by
  simp [compensator]

/-- Adjacent compensator increments are interval integrals.  Both integrability
premises are needed; nonnegativity alone does not justify this identity. -/
theorem compensator_sub_eq_integral (intensity : ℝ → ℝ) {a b : ℝ}
    (h0a : IntervalIntegrable intensity volume 0 a)
    (hab : IntervalIntegrable intensity volume a b) :
    compensator intensity b - compensator intensity a = ∫ u in a..b, intensity u := by
  have h := intervalIntegral.integral_add_adjacent_intervals h0a hab
  dsimp only [compensator]
  linarith

/-- The deterministic Eq. (25) -> Eq. (26) gap identity. -/
theorem transformedGap_eq_integral (intensity : ℝ → ℝ) (eventTime : ℕ → ℝ) (k : ℕ)
    (h0k : IntervalIntegrable intensity volume 0 (eventTime k))
    (hk : IntervalIntegrable intensity volume (eventTime k) (eventTime (k + 1))) :
    transformedGap intensity eventTime k =
      ∫ u in eventTime k..eventTime (k + 1), intensity u := by
  exact compensator_sub_eq_integral intensity h0k hk

/-- Nonnegative locally integrable intensities give a monotone compensator on
`[0,∞)`.  This is only monotonicity, not the probabilistic time-change theorem. -/
theorem compensator_mono_on_nonneg (intensity : ℝ → ℝ) {a b : ℝ}
    (_ha : 0 ≤ a) (hab : a ≤ b)
    (h0a : IntervalIntegrable intensity volume 0 a)
    (hint : IntervalIntegrable intensity volume a b)
    (hnonneg : ∀ u ∈ Icc a b, 0 ≤ intensity u) :
    compensator intensity a ≤ compensator intensity b := by
  have hgap := compensator_sub_eq_integral intensity h0a hint
  have hpos : 0 ≤ ∫ u in a..b, intensity u :=
    intervalIntegral.integral_nonneg hab hnonneg
  linarith

end

end GeoLean.Statistics.Ogata1988AI256Compensator
