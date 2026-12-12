import Mathlib

/-!
# Morphometric ratio definitions and coherent rescaling

This module contains reusable algebra for six drainage-basin morphometric
indices.  The definitions are total Lean functions; the theorems below expose
the positive-denominator premises under which their intended mathematical
quotients are well-defined.  Counts are represented by real numbers so that
all six formulas can be composed without hidden numerical coercions.

A coherent length rescaling by `s > 0` multiplies lengths by `s`, areas by
`s²`, and leaves counts and `pi` unchanged.  Thus drainage density and texture
scale by `1/s`, stream frequency by `1/s²`, and the three shape ratios are
invariant.
-/

namespace GeoLean.Hydrology.MorphometricRatios

noncomputable section

/-- Drainage density `Dd = Lu / A`. -/
def drainageDensity (Lu A : ℝ) : ℝ := Lu / A

/-- Stream frequency `Fs = Nu / A`. -/
def streamFrequency (Nu A : ℝ) : ℝ := Nu / A

/-- Texture ratio `T = N1 / P`, retaining the first-order-stream count. -/
def textureRatio (N1 P : ℝ) : ℝ := N1 / P

/-- Elongation ratio `Re = 2 * sqrt (A / pi) / Lb`. -/
def elongationRatio (A pi Lb : ℝ) : ℝ := 2 * Real.sqrt (A / pi) / Lb

/-- Circularity ratio `Rc = 4 * pi * A / P²`. -/
def circularityRatio (A pi P : ℝ) : ℝ := 4 * pi * A / P ^ 2

/-- Form factor `Rf = A / Lb²`. -/
def formFactor (A Lb : ℝ) : ℝ := A / Lb ^ 2

/-- Every denominator occurring in the six definitions is nonzero when area,
perimeter, basin length, and the chosen `pi` are positive. -/
theorem ratio_denominators_ne_zero {A P Lb pi : ℝ}
    (hA : 0 < A) (hP : 0 < P) (hLb : 0 < Lb) (hpi : 0 < pi) :
    A ≠ 0 ∧ P ≠ 0 ∧ Lb ≠ 0 ∧ pi ≠ 0 ∧ P ^ 2 ≠ 0 ∧ Lb ^ 2 ≠ 0 := by
  exact ⟨hA.ne', hP.ne', hLb.ne', hpi.ne', pow_ne_zero 2 hP.ne',
    pow_ne_zero 2 hLb.ne'⟩

/-- The square-root argument is nonnegative on the stated input domain. -/
theorem elongationRatio_sqrt_arg_nonneg {A pi : ℝ}
    (hA : 0 ≤ A) (hpi : 0 < pi) : 0 ≤ A / pi :=
  div_nonneg hA hpi.le

theorem drainageDensity_nonneg {Lu A : ℝ} (hLu : 0 ≤ Lu) (hA : 0 < A) :
    0 ≤ drainageDensity Lu A :=
  div_nonneg hLu hA.le

theorem streamFrequency_nonneg {Nu A : ℝ} (hNu : 0 ≤ Nu) (hA : 0 < A) :
    0 ≤ streamFrequency Nu A :=
  div_nonneg hNu hA.le

theorem textureRatio_nonneg {N1 P : ℝ} (hN1 : 0 ≤ N1) (hP : 0 < P) :
    0 ≤ textureRatio N1 P :=
  div_nonneg hN1 hP.le

theorem elongationRatio_nonneg {A pi Lb : ℝ}
    (_hA : 0 ≤ A) (_hpi : 0 < pi) (hLb : 0 < Lb) :
    0 ≤ elongationRatio A pi Lb := by
  exact div_nonneg
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hLb.le

theorem circularityRatio_nonneg {A pi P : ℝ}
    (hA : 0 ≤ A) (hpi : 0 < pi) (hP : 0 < P) :
    0 ≤ circularityRatio A pi P := by
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hpi.le) hA)
    (pow_pos hP 2).le

theorem formFactor_nonneg {A Lb : ℝ} (hA : 0 ≤ A) (hLb : 0 < Lb) :
    0 ≤ formFactor A Lb :=
  div_nonneg hA (pow_pos hLb 2).le

/-- Coherent rescaling gives drainage density its inverse-length dimension. -/
theorem drainageDensity_rescale (Lu A s : ℝ) (hA : A ≠ 0) (hs : s ≠ 0) :
    drainageDensity (s * Lu) (s ^ 2 * A) = drainageDensity Lu A / s := by
  unfold drainageDensity
  field_simp [hA, hs]

/-- Coherent rescaling gives stream frequency its inverse-area dimension. -/
theorem streamFrequency_rescale (Nu A s : ℝ) (hA : A ≠ 0) (hs : s ≠ 0) :
    streamFrequency Nu (s ^ 2 * A) = streamFrequency Nu A / s ^ 2 := by
  unfold streamFrequency
  field_simp [hA, hs]

/-- Coherent rescaling gives texture ratio its inverse-length dimension. -/
theorem textureRatio_rescale (N1 P s : ℝ) (hP : P ≠ 0) (hs : s ≠ 0) :
    textureRatio N1 (s * P) = textureRatio N1 P / s := by
  unfold textureRatio
  field_simp [hP, hs]

/-- Elongation ratio is invariant under a positive coherent length rescaling. -/
theorem elongationRatio_rescale (A pi Lb s : ℝ) (hLb : Lb ≠ 0) (hs : 0 < s) :
    elongationRatio (s ^ 2 * A) pi (s * Lb) = elongationRatio A pi Lb := by
  have harg : s ^ 2 * A / pi = s ^ 2 * (A / pi) := by ring
  unfold elongationRatio
  rw [harg, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  field_simp [hLb, hs.ne']

/-- Circularity ratio is invariant under a coherent length rescaling. -/
theorem circularityRatio_rescale (A pi P s : ℝ) (hP : P ≠ 0) (hs : s ≠ 0) :
    circularityRatio (s ^ 2 * A) pi (s * P) = circularityRatio A pi P := by
  unfold circularityRatio
  field_simp [hP, hs]

/-- Form factor is invariant under a coherent length rescaling. -/
theorem formFactor_rescale (A Lb s : ℝ) (hLb : Lb ≠ 0) (hs : s ≠ 0) :
    formFactor (s ^ 2 * A) (s * Lb) = formFactor A Lb := by
  unfold formFactor
  field_simp [hLb, hs]

/-- Half of one unit in the last displayed decimal place. -/
def decimalHalfStep (decimalPlaces : ℕ) : ℝ :=
  (1 / 2 : ℝ) / 10 ^ decimalPlaces

/-- Exact interval characterization of rounding to `decimalPlaces`, with a
lower tie included and an upper tie excluded (ties toward positive infinity).
For the nonnegative ratios in this package this is ordinary half-up rounding. -/
def RoundsToHalfUp (value displayed : ℝ) (decimalPlaces : ℕ) : Prop :=
  displayed - decimalHalfStep decimalPlaces ≤ value ∧
    value < displayed + decimalHalfStep decimalPlaces

end

end GeoLean.Hydrology.MorphometricRatios
