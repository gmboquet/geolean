import Mathlib.Tactic
import Mathlib.Topology.Algebra.Order.Field

/-!
# Dual-site Langmuir coverage and empirical adsorbed density

Hu, Zhang, Liu, and Thaika, *A developed dual-site Langmuir model to represent
the high-pressure methane adsorption and thermodynamic parameters in shale*,
International Journal of Coal Science & Technology 10, article 59 (2023), DOI
`10.1007/s40789-023-00629-x`; original PDF SHA-256
`8b491d150a85fad7a27436ea46b6e5c91eecde82e3426f131bca9256ba5d058a`.
The source anchor is physical page 5, Eqs. (2)--(7).

For fixed positive affinity coefficients `K₁` and `K₂`, this module proves the
finite-pressure domain properties of the dual-site coverage in Eqs. (5)--(6):
nonnegativity, the strict upper bound one, the zero-pressure value, strict
pressure monotonicity, a positive pressure derivative, and the limit one at
infinite pressure. The weights are `(1 - α)` and `α`, with `0 ≤ α ≤ 1`.

The empirical density in Eqs. (2)--(3) is represented separately as
`[a * P / (b + P)] / D`, where `D = 1 + β * (T - T₀)` in the source. Under
positive `a`, `b`, and `D`, it is positive at positive pressure and strictly
increasing in pressure. At zero pressure it is zero. Consequently the Gibbs
factor in Eqs. (1) and (4), whose denominator is the adsorbed density, is
explicitly excluded at zero pressure; Lean's total division is not interpreted
as assigning that singular physical expression a value.

These are properties of the prescribed coverage and empirical density only.
No monotonicity, positivity, limit, or numerical claim about excess adsorption
is made, and no fitted parameter or author workflow is reproduced.
-/

namespace GeoLean.Dynamics.DualSiteLangmuirCoverage

open Filter Set
open scoped Topology

/-- One Langmuir-site contribution `K * P / (1 + K * P)` in Eq. (6). -/
noncomputable def langmuirSite (K P : ℝ) : ℝ := K * P / (1 + K * P)

/-- The dual-site coverage `θ` in Eqs. (5)--(6). -/
noncomputable def dualSiteCoverage (K₁ K₂ α P : ℝ) : ℝ :=
  (1 - α) * langmuirSite K₁ P + α * langmuirSite K₂ P

/-- The explicit pressure derivative of dual-site coverage at fixed `K₁`,
`K₂`, and `α`; this is the denominator reciprocal printed in Eq. (18). -/
noncomputable def dualSiteCoveragePressureDerivative (K₁ K₂ α P : ℝ) : ℝ :=
  (1 - α) * (K₁ / (1 + K₁ * P) ^ 2) + α * (K₂ / (1 + K₂ * P) ^ 2)

/-- Each finite-pressure Langmuir denominator is strictly positive. -/
theorem langmuirDenominator_pos {K P : ℝ} (KPositive : 0 < K)
    (pressureNonnegative : 0 ≤ P) : 0 < 1 + K * P := by
  have productNonnegative : 0 ≤ K * P := mul_nonneg KPositive.le pressureNonnegative
  linarith

/-- A single-site contribution is nonnegative on the stated domain. -/
theorem langmuirSite_nonneg {K P : ℝ} (KPositive : 0 < K)
    (pressureNonnegative : 0 ≤ P) : 0 ≤ langmuirSite K P := by
  exact div_nonneg (mul_nonneg KPositive.le pressureNonnegative)
    (langmuirDenominator_pos KPositive pressureNonnegative).le

/-- A single-site contribution is strictly below one at finite pressure. -/
theorem langmuirSite_lt_one {K P : ℝ} (KPositive : 0 < K)
    (pressureNonnegative : 0 ≤ P) : langmuirSite K P < 1 := by
  apply (div_lt_one (langmuirDenominator_pos KPositive pressureNonnegative)).2
  linarith

/-- Each single-site contribution is strictly increasing on nonnegative
pressures, including the endpoint zero. -/
theorem langmuirSite_strictMonoOn_nonneg {K : ℝ} (KPositive : 0 < K) :
    StrictMonoOn (fun P : ℝ => langmuirSite K P) (Ici 0) := by
  intro lowerPressure lowerNonnegative upperPressure upperNonnegative pressureOrder
  apply (div_lt_div_iff₀
    (langmuirDenominator_pos KPositive lowerNonnegative)
    (langmuirDenominator_pos KPositive upperNonnegative)).2
  have positiveGap : 0 < K * (upperPressure - lowerPressure) :=
    mul_pos KPositive (sub_pos.mpr pressureOrder)
  nlinarith

/-- The derivative of one site at fixed positive `K` is
`K / (1 + K * P)^2`. -/
theorem hasDerivAt_langmuirSite {K P : ℝ} (KPositive : 0 < K)
    (pressureNonnegative : 0 ≤ P) :
    HasDerivAt (fun pressure : ℝ => langmuirSite K pressure)
      (K / (1 + K * P) ^ 2) P := by
  have numeratorDerivative : HasDerivAt (fun pressure : ℝ => K * pressure) K P := by
    simpa using (hasDerivAt_id P).const_mul K
  have denominatorDerivative : HasDerivAt (fun pressure : ℝ => 1 + K * pressure) K P := by
    simpa using (hasDerivAt_id P).const_mul K |>.const_add 1
  have denominatorNonzero : 1 + K * P ≠ 0 :=
    ne_of_gt (langmuirDenominator_pos KPositive pressureNonnegative)
  unfold langmuirSite
  convert numeratorDerivative.div denominatorDerivative denominatorNonzero using 1
  ring

/-- Dual-site coverage is nonnegative on the full stated domain. -/
theorem dualSiteCoverage_nonneg {K₁ K₂ α P : ℝ}
    (K₁Positive : 0 < K₁) (K₂Positive : 0 < K₂)
    (alphaNonnegative : 0 ≤ α) (alphaLeOne : α ≤ 1)
    (pressureNonnegative : 0 ≤ P) : 0 ≤ dualSiteCoverage K₁ K₂ α P := by
  exact add_nonneg
    (mul_nonneg (sub_nonneg.mpr alphaLeOne)
      (langmuirSite_nonneg K₁Positive pressureNonnegative))
    (mul_nonneg alphaNonnegative (langmuirSite_nonneg K₂Positive pressureNonnegative))

/-- Dual-site coverage is strictly below one at every finite nonnegative
pressure. The case split handles either endpoint of the weight interval. -/
theorem dualSiteCoverage_lt_one {K₁ K₂ α P : ℝ}
    (K₁Positive : 0 < K₁) (K₂Positive : 0 < K₂)
    (alphaNonnegative : 0 ≤ α) (alphaLeOne : α ≤ 1)
    (pressureNonnegative : 0 ≤ P) : dualSiteCoverage K₁ K₂ α P < 1 := by
  rcases eq_or_lt_of_le alphaNonnegative with alphaZero | alphaPositive
  · subst α
    simpa [dualSiteCoverage] using langmuirSite_lt_one K₁Positive pressureNonnegative
  · have firstLe :
        (1 - α) * langmuirSite K₁ P ≤ (1 - α) * 1 :=
      mul_le_mul_of_nonneg_left (langmuirSite_lt_one K₁Positive pressureNonnegative).le
        (sub_nonneg.mpr alphaLeOne)
    have secondLt : α * langmuirSite K₂ P < α * 1 :=
      mul_lt_mul_of_pos_left (langmuirSite_lt_one K₂Positive pressureNonnegative)
        alphaPositive
    unfold dualSiteCoverage
    linarith

/-- The exact zero-pressure coverage is zero. -/
theorem dualSiteCoverage_zero (K₁ K₂ α : ℝ) :
    dualSiteCoverage K₁ K₂ α 0 = 0 := by
  simp [dualSiteCoverage, langmuirSite]

/-- For fixed positive affinities and a fixed weight in `[0,1]`, dual-site
coverage is strictly increasing on nonnegative pressures. -/
theorem dualSiteCoverage_strictMonoOn_nonneg {K₁ K₂ α : ℝ}
    (K₁Positive : 0 < K₁) (K₂Positive : 0 < K₂)
    (alphaNonnegative : 0 ≤ α) (alphaLeOne : α ≤ 1) :
    StrictMonoOn (fun P : ℝ => dualSiteCoverage K₁ K₂ α P) (Ici 0) := by
  intro lowerPressure lowerNonnegative upperPressure upperNonnegative pressureOrder
  rcases eq_or_lt_of_le alphaNonnegative with alphaZero | alphaPositive
  · subst α
    simpa [dualSiteCoverage] using
      langmuirSite_strictMonoOn_nonneg K₁Positive lowerNonnegative upperNonnegative pressureOrder
  · have firstLe : langmuirSite K₁ lowerPressure ≤ langmuirSite K₁ upperPressure :=
      (langmuirSite_strictMonoOn_nonneg K₁Positive lowerNonnegative upperNonnegative
        pressureOrder).le
    have secondLt : langmuirSite K₂ lowerPressure < langmuirSite K₂ upperPressure :=
      langmuirSite_strictMonoOn_nonneg K₂Positive lowerNonnegative upperNonnegative pressureOrder
    have weightedFirstLe :
        (1 - α) * langmuirSite K₁ lowerPressure ≤
          (1 - α) * langmuirSite K₁ upperPressure :=
      mul_le_mul_of_nonneg_left firstLe (sub_nonneg.mpr alphaLeOne)
    have weightedSecondLt :
        α * langmuirSite K₂ lowerPressure < α * langmuirSite K₂ upperPressure :=
      mul_lt_mul_of_pos_left secondLt alphaPositive
    unfold dualSiteCoverage
    linarith

/-- At fixed affinities and weight, dual-site coverage has the explicit
pressure derivative from the reviewed Eqs. (6) and (18). -/
theorem hasDerivAt_dualSiteCoverage {K₁ K₂ α P : ℝ}
    (K₁Positive : 0 < K₁) (K₂Positive : 0 < K₂)
    (pressureNonnegative : 0 ≤ P) :
    HasDerivAt (fun pressure : ℝ => dualSiteCoverage K₁ K₂ α pressure)
      (dualSiteCoveragePressureDerivative K₁ K₂ α P) P := by
  exact ((hasDerivAt_langmuirSite K₁Positive pressureNonnegative).const_mul (1 - α)).add
    ((hasDerivAt_langmuirSite K₂Positive pressureNonnegative).const_mul α)

/-- The actual `deriv` of dual-site coverage equals its explicit positive
pressure-derivative expression. -/
theorem deriv_dualSiteCoverage {K₁ K₂ α P : ℝ}
    (K₁Positive : 0 < K₁) (K₂Positive : 0 < K₂)
    (pressureNonnegative : 0 ≤ P) :
    deriv (fun pressure : ℝ => dualSiteCoverage K₁ K₂ α pressure) P =
      dualSiteCoveragePressureDerivative K₁ K₂ α P :=
  (hasDerivAt_dualSiteCoverage K₁Positive K₂Positive pressureNonnegative).deriv

/-- The pressure derivative is strictly positive throughout the stated domain,
including when one mixing weight is zero. -/
theorem dualSiteCoveragePressureDerivative_pos {K₁ K₂ α P : ℝ}
    (K₁Positive : 0 < K₁) (K₂Positive : 0 < K₂)
    (alphaNonnegative : 0 ≤ α) (alphaLeOne : α ≤ 1)
    (pressureNonnegative : 0 ≤ P) :
    0 < dualSiteCoveragePressureDerivative K₁ K₂ α P := by
  have firstPositive : 0 < K₁ / (1 + K₁ * P) ^ 2 :=
    div_pos K₁Positive (sq_pos_of_pos (langmuirDenominator_pos K₁Positive pressureNonnegative))
  have secondPositive : 0 < K₂ / (1 + K₂ * P) ^ 2 :=
    div_pos K₂Positive (sq_pos_of_pos (langmuirDenominator_pos K₂Positive pressureNonnegative))
  rcases eq_or_lt_of_le alphaNonnegative with alphaZero | alphaPositive
  · subst α
    simpa [dualSiteCoveragePressureDerivative] using firstPositive
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr alphaLeOne) firstPositive.le)
      (mul_pos alphaPositive secondPositive)

/-- As pressure tends to infinity, each single-site contribution tends to one. -/
theorem langmuirSite_tendsto_atTop {K : ℝ} (KPositive : 0 < K) :
    Tendsto (fun P : ℝ => langmuirSite K P) atTop (𝓝 1) := by
  have diverges : Tendsto (fun P : ℝ => 1 + K * P) atTop atTop :=
    tendsto_atTop_add_const_left atTop 1 (Tendsto.const_mul_atTop KPositive tendsto_id)
  have inverse : Tendsto (fun P : ℝ => (1 + K * P)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp diverges
  have approaches : Tendsto (fun P : ℝ => 1 - (1 + K * P)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub inverse :
      Tendsto (fun P : ℝ => 1 - (1 + K * P)⁻¹) atTop (𝓝 (1 - 0)))
  apply approaches.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with P pressureNonnegative
  have denominatorNonzero : 1 + K * P ≠ 0 :=
    ne_of_gt (langmuirDenominator_pos KPositive pressureNonnegative)
  unfold langmuirSite
  field_simp [denominatorNonzero]
  ring

/-- The limiting dual-site coverage at infinite pressure is one; this is a
limit, not an attained finite-pressure value. -/
theorem dualSiteCoverage_tendsto_atTop {K₁ K₂ α : ℝ}
    (K₁Positive : 0 < K₁) (K₂Positive : 0 < K₂) :
    Tendsto (fun P : ℝ => dualSiteCoverage K₁ K₂ α P) atTop (𝓝 1) := by
  have limit :
      Tendsto (fun P : ℝ =>
        (1 - α) * langmuirSite K₁ P + α * langmuirSite K₂ P) atTop
        (𝓝 ((1 - α) * 1 + α * 1)) :=
    (tendsto_const_nhds.mul (langmuirSite_tendsto_atTop K₁Positive)).add
      (tendsto_const_nhds.mul (langmuirSite_tendsto_atTop K₂Positive))
  simpa only [dualSiteCoverage, mul_one, sub_add_cancel] using limit

/-- Empirical adsorbed-phase density from Eqs. (2)--(3), with
`D = 1 + β * (T - T₀)` held fixed for pressure monotonicity. -/
noncomputable def empiricalAdsorbedDensity (a b D P : ℝ) : ℝ := (a * P / (b + P)) / D

/-- The Gibbs factor in Eqs. (1) and (4). Its physical domain separately
requires nonzero adsorbed density. -/
noncomputable def gibbsFactor (gasDensity adsorbedDensity : ℝ) : ℝ :=
  1 - gasDensity / adsorbedDensity

/-- Physical domain predicate for division by adsorbed density in the Gibbs
factor. This deliberately excludes Lean's totalized division at zero. -/
noncomputable def GibbsFactorDomain (adsorbedDensity : ℝ) : Prop := adsorbedDensity ≠ 0

/-- The pressure denominator in the empirical density is positive when `b` is
positive and pressure is nonnegative. -/
theorem empiricalDensityPressureDenominator_pos {b P : ℝ}
    (bPositive : 0 < b) (pressureNonnegative : 0 ≤ P) : 0 < b + P := by
  linarith

/-- Under positive `a`, `b`, and `D`, empirical adsorbed density is strictly
positive at every strictly positive pressure. -/
theorem empiricalAdsorbedDensity_pos {a b D P : ℝ}
    (aPositive : 0 < a) (bPositive : 0 < b) (DPositive : 0 < D)
    (pressurePositive : 0 < P) : 0 < empiricalAdsorbedDensity a b D P := by
  exact div_pos
    (div_pos (mul_pos aPositive pressurePositive)
      (empiricalDensityPressureDenominator_pos bPositive pressurePositive.le)) DPositive

/-- With `a`, `b`, and `D` fixed and positive, empirical adsorbed density is
strictly increasing on positive pressures. -/
theorem empiricalAdsorbedDensity_strictMonoOn_positive {a b D : ℝ}
    (aPositive : 0 < a) (bPositive : 0 < b) (DPositive : 0 < D) :
    StrictMonoOn (fun P : ℝ => empiricalAdsorbedDensity a b D P) (Ioi 0) := by
  intro lowerPressure lowerPositive upperPressure upperPositive pressureOrder
  unfold empiricalAdsorbedDensity
  apply div_lt_div_of_pos_right _ DPositive
  apply (div_lt_div_iff₀
    (empiricalDensityPressureDenominator_pos bPositive lowerPositive.le)
    (empiricalDensityPressureDenominator_pos bPositive upperPositive.le)).2
  have positiveGap : 0 < a * b * (upperPressure - lowerPressure) :=
    mul_pos (mul_pos aPositive bPositive) (sub_pos.mpr pressureOrder)
  nlinarith

/-- The empirical density vanishes exactly at zero pressure. -/
theorem empiricalAdsorbedDensity_zero (a b D : ℝ) :
    empiricalAdsorbedDensity a b D 0 = 0 := by
  simp [empiricalAdsorbedDensity]

/-- At positive pressure the empirical density supplies the nonzero denominator
required by the Gibbs factor in Eqs. (1) and (4). -/
theorem gibbsFactorDomain_of_positive_pressure {a b D P : ℝ}
    (aPositive : 0 < a) (bPositive : 0 < b) (DPositive : 0 < D)
    (pressurePositive : 0 < P) :
    GibbsFactorDomain (empiricalAdsorbedDensity a b D P) :=
  ne_of_gt (empiricalAdsorbedDensity_pos aPositive bPositive DPositive pressurePositive)

/-- Zero pressure is explicitly outside the Gibbs-factor domain because the
empirical adsorbed density is zero there. No finite zero-pressure Gibbs factor
or excess-adsorption value is inferred from Lean's total division. -/
theorem not_gibbsFactorDomain_zero_pressure (a b D : ℝ) :
    ¬ GibbsFactorDomain (empiricalAdsorbedDensity a b D 0) := by
  simp [GibbsFactorDomain, empiricalAdsorbedDensity]

#print axioms langmuirSite
#print axioms dualSiteCoverage
#print axioms dualSiteCoveragePressureDerivative
#print axioms empiricalAdsorbedDensity
#print axioms gibbsFactor
#print axioms GibbsFactorDomain
#print axioms langmuirDenominator_pos
#print axioms langmuirSite_nonneg
#print axioms langmuirSite_lt_one
#print axioms langmuirSite_strictMonoOn_nonneg
#print axioms hasDerivAt_langmuirSite
#print axioms dualSiteCoverage_nonneg
#print axioms dualSiteCoverage_lt_one
#print axioms dualSiteCoverage_zero
#print axioms dualSiteCoverage_strictMonoOn_nonneg
#print axioms hasDerivAt_dualSiteCoverage
#print axioms deriv_dualSiteCoverage
#print axioms dualSiteCoveragePressureDerivative_pos
#print axioms langmuirSite_tendsto_atTop
#print axioms dualSiteCoverage_tendsto_atTop
#print axioms empiricalDensityPressureDenominator_pos
#print axioms empiricalAdsorbedDensity_pos
#print axioms empiricalAdsorbedDensity_strictMonoOn_positive
#print axioms empiricalAdsorbedDensity_zero
#print axioms gibbsFactorDomain_of_positive_pressure
#print axioms not_gibbsFactorDomain_zero_pressure

end GeoLean.Dynamics.DualSiteLangmuirCoverage
