import Mathlib.Tactic

/-!
# PICO ocean-box conservation and approximation identities

Reese et al., The Cryosphere 12 (2018), DOI 10.5194/tc-12-1969-2018,
physical PDF pp. 3–5, 13–14. Conditional consequences of main-text
equations (1)–(13), Appendix (A1)–(A13), and Appendix B's idealized
ring geometry. The source's constitutive and discretization rules are
explicit premises, not consequences of field conservation alone.

These are exact algebraic consequences of the paper's declared box transports,
interface-flux conditions and linearized equation of state. They expose the
terms omitted in the analytic approximation and identify a printed sign
inconsistency in the Appendix. They do not establish smallness of those terms
in the Antarctic experiment or validate the PISM implementation.
-/

namespace GeoLean.Dynamics.PICOBoxBalance

def linearSeawaterDensity (referenceDensity thermalExpansion saltContraction
    referenceTemperature referenceSalinity temperature salinity : ℝ) : ℝ :=
  referenceDensity * (1 - thermalExpansion * (temperature - referenceTemperature) +
    saltContraction * (salinity - referenceSalinity))

/-- Paper Eq. (3) and Eq. (4) give the Appendix (A9) overturning form. -/
theorem overturning_from_linear_equation_of_state
    (referenceDensity thermalExpansion saltContraction referenceTemperature
      referenceSalinity temperatureZero salinityZero temperatureOne salinityOne
      overturningCoefficient : ℝ) :
    overturningCoefficient *
      (linearSeawaterDensity referenceDensity thermalExpansion saltContraction
          referenceTemperature referenceSalinity temperatureZero salinityZero -
       linearSeawaterDensity referenceDensity thermalExpansion saltContraction
          referenceTemperature referenceSalinity temperatureOne salinityOne) =
    overturningCoefficient * referenceDensity *
      (saltContraction * (salinityZero - salinityOne) -
       thermalExpansion * (temperatureZero - temperatureOne)) := by
  unfold linearSeawaterDensity
  ring

/-- A positive density contrast produces positive overturning when `C > 0`. -/
theorem positive_overturning_from_density_contrast
    (coefficient densityZero densityOne : ℝ)
    (coefficientPositive : 0 < coefficient)
    (densityContrastPositive : densityOne < densityZero) :
    0 < coefficient * (densityZero - densityOne) := by
  exact mul_pos coefficientPositive (sub_pos.mpr densityContrastPositive)

/-- Substitution of the interface heat-flux balance into steady Eq. (1).
The final term is omitted in the paper's simplified Appendix (A4). -/
theorem steady_heat_balance_residual
    (q area exchangeVelocity interfaceTemperature temperature
      upstreamTemperature melt iceWaterDensityRatio latentTemperature : ℝ)
    (interfaceFlux :
      exchangeVelocity * (interfaceTemperature - temperature) =
        -iceWaterDensityRatio * latentTemperature * melt) :
    q * (upstreamTemperature - temperature) +
      area * exchangeVelocity * (interfaceTemperature - temperature) +
      area * melt * (interfaceTemperature - temperature) =
    q * (upstreamTemperature - temperature) -
      area * iceWaterDensityRatio * latentTemperature * melt +
      area * melt * (interfaceTemperature - temperature) := by
  calc
    _ = q * (upstreamTemperature - temperature) +
        area * (exchangeVelocity * (interfaceTemperature - temperature)) +
        area * melt * (interfaceTemperature - temperature) := by ring
    _ = _ := by rw [interfaceFlux]; ring

/-- Substitution of the interface salt-flux balance into steady Eq. (2).
The final term is omitted in the paper's simplified Appendix (A4). -/
theorem steady_salt_balance_residual
    (q area exchangeVelocity interfaceSalinity salinity upstreamSalinity melt
      iceWaterDensityRatio : ℝ)
    (interfaceFlux :
      exchangeVelocity * (interfaceSalinity - salinity) =
        -iceWaterDensityRatio * interfaceSalinity * melt) :
    q * (upstreamSalinity - salinity) +
      area * exchangeVelocity * (interfaceSalinity - salinity) +
      area * melt * (interfaceSalinity - salinity) =
    q * (upstreamSalinity - salinity) - area * melt * salinity +
      area * melt * (1 - iceWaterDensityRatio) * interfaceSalinity := by
  calc
    _ = q * (upstreamSalinity - salinity) +
        area * (exchangeVelocity * (interfaceSalinity - salinity)) +
        area * melt * (interfaceSalinity - salinity) := by ring
    _ = _ := by rw [interfaceFlux]; ring

/-- Exact identity for the approximation in Appendix (A8):
`S*x/(νλ+x)` is replaced by `S*x/(νλ)`. -/
theorem appendix_A8_approximation_error
    (upstreamSalinity temperatureDrop latentScale : ℝ)
    (latentScaleNonzero : latentScale ≠ 0)
    (denominatorNonzero : latentScale + temperatureDrop ≠ 0) :
    upstreamSalinity * temperatureDrop / latentScale -
      upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop) =
    upstreamSalinity * temperatureDrop * temperatureDrop /
      (latentScale * (latentScale + temperatureDrop)) := by
  field_simp
  ring

/-- The relative error of Appendix (A8) equals the ratio of temperature
drop to `νλ`, whenever the exact salinity change is nonzero. -/
theorem appendix_A8_relative_error
    (upstreamSalinity temperatureDrop latentScale : ℝ)
    (salinityNonzero : upstreamSalinity ≠ 0)
    (temperatureDropNonzero : temperatureDrop ≠ 0)
    (latentScaleNonzero : latentScale ≠ 0)
    (denominatorNonzero : latentScale + temperatureDrop ≠ 0) :
    (upstreamSalinity * temperatureDrop / latentScale -
      upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop)) /
      (upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop)) =
    temperatureDrop / latentScale := by
  field_simp
  ring

/-- Source anchor: Reese et al. (2018), physical PDF p. 13, Appendix (A8).
The exact salinity drop is `y = S*x/(νλ+x)` and (A8) replaces it by
`S*x/(νλ)` under the printed regime `x ≪ νλ`.  Writing `ε` for an explicit
bound on `x/(νλ)`, the approximation-minus-exact error is nonnegative and at
most `ε*y`.  Nonnegative salinity and temperature drop and positive `νλ` are
premises; the theorem does not assert the empirical smallness of `x`. -/
theorem appendix_A8_approximation_error_bound
    (upstreamSalinity temperatureDrop latentScale errorBound : ℝ)
    (salinityNonnegative : 0 ≤ upstreamSalinity)
    (temperatureDropNonnegative : 0 ≤ temperatureDrop)
    (latentScalePositive : 0 < latentScale)
    (approximationRegime : temperatureDrop ≤ errorBound * latentScale) :
    0 ≤ upstreamSalinity * temperatureDrop / latentScale -
        upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop) ∧
      upstreamSalinity * temperatureDrop / latentScale -
        upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop) ≤
      errorBound * (upstreamSalinity * temperatureDrop /
        (latentScale + temperatureDrop)) := by
  have denominatorPositive : 0 < latentScale + temperatureDrop :=
    add_pos_of_pos_of_nonneg latentScalePositive temperatureDropNonnegative
  have latentScaleNonzero : latentScale ≠ 0 := ne_of_gt latentScalePositive
  have denominatorNonzero : latentScale + temperatureDrop ≠ 0 :=
    ne_of_gt denominatorPositive
  have exactNonnegative :
      0 ≤ upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop) :=
    div_nonneg (mul_nonneg salinityNonnegative temperatureDropNonnegative)
      (le_of_lt denominatorPositive)
  have ratioNonnegative : 0 ≤ temperatureDrop / latentScale :=
    div_nonneg temperatureDropNonnegative (le_of_lt latentScalePositive)
  have ratioLe : temperatureDrop / latentScale ≤ errorBound :=
    (div_le_iff₀ latentScalePositive).2 approximationRegime
  have errorFactorization :
      upstreamSalinity * temperatureDrop / latentScale -
        upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop) =
      (upstreamSalinity * temperatureDrop / (latentScale + temperatureDrop)) *
        (temperatureDrop / latentScale) := by
    field_simp [latentScaleNonzero, denominatorNonzero]
    ring
  rw [errorFactorization]
  constructor
  · exact mul_nonneg exactNonnegative ratioNonnegative
  · calc
      _ ≤ (upstreamSalinity * temperatureDrop /
          (latentScale + temperatureDrop)) * errorBound :=
        mul_le_mul_of_nonneg_left ratioLe exactNonnegative
      _ = _ := mul_comm _ _

/-- The common freezing-temperature expression in Appendix (A5) becomes
`T* + x - a y` after the source's substitutions preceding (A6). -/
theorem appendix_freezing_difference_substitution
    (freezingSlope freezingIntercept pressureCoefficient pressure
      upstreamTemperature temperature upstreamSalinity salinity : ℝ) :
    freezingSlope * salinity + freezingIntercept -
      pressureCoefficient * pressure - temperature =
      (freezingSlope * upstreamSalinity + freezingIntercept -
        pressureCoefficient * pressure - upstreamTemperature) +
        (upstreamTemperature - temperature) -
        freezingSlope * (upstreamSalinity - salinity) := by
  ring

/-- Simplified steady heat balance (A4) and melt law (A5) give (A6).
The latent scale `νλ` must be nonzero to define the melt law. -/
theorem appendix_A6_from_heat_balance
    (q area latentScale melt effectiveExchange freezingDifference
      temperatureDrop : ℝ)
    (hlatent : latentScale ≠ 0)
    (hheat : q * temperatureDrop - area * latentScale * melt = 0)
    (hmelt : melt = -effectiveExchange / latentScale * freezingDifference) :
    q * temperatureDrop +
      (area * effectiveExchange) * freezingDifference = 0 := by
  rw [hmelt] at hheat
  field_simp at hheat
  nlinarith [hheat]

/-- Simplified steady salt balance (A4) and melt law (A5) give (A7).
The input `salinityDrop` is `S_(k-1)-S_k`; therefore ambient salinity is
`upstreamSalinity-salinityDrop`. -/
theorem appendix_A7_from_salt_balance
    (q area latentScale melt effectiveExchange freezingDifference
      upstreamSalinity salinityDrop : ℝ)
    (hlatent : latentScale ≠ 0)
    (hsalt : q * salinityDrop -
      area * melt * (upstreamSalinity - salinityDrop) = 0)
    (hmelt : melt = -effectiveExchange / latentScale * freezingDifference) :
    q * salinityDrop +
      ((area * effectiveExchange) / latentScale) *
        (upstreamSalinity - salinityDrop) * freezingDifference = 0 := by
  rw [hmelt] at hsalt
  field_simp [hlatent] at hsalt ⊢
  nlinarith [hsalt]

/-- Eliminating the shared freezing expression from (A6) and (A7) gives
the *exact* salinity drop printed immediately before approximation (A8).
The paper assumes `q > 0`; nonzero `q` is sufficient for this algebra. -/
theorem appendix_exact_salinity_drop
    (q g1 latentScale upstreamSalinity temperatureDrop salinityDrop
      freezingDifference : ℝ)
    (hq : q ≠ 0) (hlatent : latentScale ≠ 0)
    (hden : latentScale + temperatureDrop ≠ 0)
    (hA6 : q * temperatureDrop + g1 * freezingDifference = 0)
    (hA7 : q * salinityDrop +
      (g1 / latentScale) * (upstreamSalinity - salinityDrop) *
        freezingDifference = 0) :
    salinityDrop =
      upstreamSalinity * temperatureDrop /
        (latentScale + temperatureDrop) := by
  have h7 :
      q * latentScale * salinityDrop +
        g1 * (upstreamSalinity - salinityDrop) * freezingDifference = 0 := by
    have hc := congrArg (fun z : ℝ => latentScale * z) hA7
    field_simp at hc
    nlinarith [hc]
  have hqrelation :
      q * ((latentScale + temperatureDrop) * salinityDrop -
        upstreamSalinity * temperatureDrop) = 0 := by
    linear_combination h7 - (upstreamSalinity - salinityDrop) * hA6
  have hlinear : (latentScale + temperatureDrop) * salinityDrop =
      upstreamSalinity * temperatureDrop := by
    have hz := (mul_eq_zero.mp hqrelation).resolve_left hq
    nlinarith [hz]
  exact (eq_div_iff hden).2 (by nlinarith [hlinear])

/-- Source anchor: Reese et al. (2018), physical PDF p. 13, Appendix (A6)--(A8).
The exact salinity drop derived from (A6) and (A7) is bounded against its (A8)
approximation.  The error is nonnegative and at most `errorBound` times the
exact drop whenever `temperatureDrop / latentScale ≤ errorBound`.  The regime
is an explicit premise, not an asserted empirical epsilon for the paper's runs. -/
theorem appendix_A8_source_salinity_drop_error_bound
    (q g1 latentScale upstreamSalinity temperatureDrop salinityDrop
      freezingDifference errorBound : ℝ)
    (hq : q ≠ 0)
    (salinityNonnegative : 0 ≤ upstreamSalinity)
    (temperatureDropNonnegative : 0 ≤ temperatureDrop)
    (latentScalePositive : 0 < latentScale)
    (approximationRegime : temperatureDrop ≤ errorBound * latentScale)
    (hA6 : q * temperatureDrop + g1 * freezingDifference = 0)
    (hA7 : q * salinityDrop +
      (g1 / latentScale) * (upstreamSalinity - salinityDrop) *
        freezingDifference = 0) :
    0 ≤ upstreamSalinity * temperatureDrop / latentScale - salinityDrop ∧
      upstreamSalinity * temperatureDrop / latentScale - salinityDrop ≤
        errorBound * salinityDrop := by
  have denominatorPositive : 0 < latentScale + temperatureDrop :=
    add_pos_of_pos_of_nonneg latentScalePositive temperatureDropNonnegative
  have latentScaleNonzero : latentScale ≠ 0 := ne_of_gt latentScalePositive
  have denominatorNonzero : latentScale + temperatureDrop ≠ 0 :=
    ne_of_gt denominatorPositive
  have exactDrop : salinityDrop =
      upstreamSalinity * temperatureDrop /
        (latentScale + temperatureDrop) :=
    appendix_exact_salinity_drop q g1 latentScale upstreamSalinity temperatureDrop
      salinityDrop freezingDifference hq latentScaleNonzero denominatorNonzero hA6 hA7
  rw [exactDrop]
  exact appendix_A8_approximation_error_bound upstreamSalinity temperatureDrop
    latentScale errorBound salinityNonnegative temperatureDropNonnegative
    latentScalePositive approximationRegime

/-- Appendix (A13): for boxes after the grounding-line box, inserting the
*approximated* (A8) salinity drop into (A6) gives the closed temperature
drop. The denominator is explicitly guarded. Here `g2 = g1/(νλ)`, exactly
as defined before (A6) in the source appendix. -/
theorem appendix_A13_temperature_drop
    (q g1 latentScale upstreamSalinity freezingSlope referenceFreezing
      temperatureDrop : ℝ)
    (hlatent : latentScale ≠ 0)
    (hden : q + g1 - (g1 / latentScale) * freezingSlope *
      upstreamSalinity ≠ 0)
    (hA6withA8 :
      q * temperatureDrop +
        g1 * (referenceFreezing + temperatureDrop -
          freezingSlope *
            (upstreamSalinity * temperatureDrop / latentScale)) = 0) :
    temperatureDrop =
      -g1 * referenceFreezing /
        (q + g1 - (g1 / latentScale) * freezingSlope *
          upstreamSalinity) := by
  apply (eq_div_iff hden).2
  field_simp [hlatent] at hA6withA8 ⊢
  nlinarith [hA6withA8]

/-- Appendix (A12), positive square-root branch. In the source, `a` is
`β S₀/(νλ) - α`, `b` is `g₁/(Cρ*)`, and `t` is `T*`.
The discriminant and leading coefficient conditions are stated explicitly. -/
theorem appendix_A12_positive_branch_root
    (a b t x : ℝ)
    (ha : a ≠ 0)
    (hdisc : 0 ≤ (b / (2 * a)) ^ 2 - b * t / a)
    (hbranch : x = -b / (2 * a) +
      Real.sqrt ((b / (2 * a)) ^ 2 - b * t / a)) :
    a * x ^ 2 + b * x + b * t = 0 := by
  have hcomplete :
      a * x ^ 2 + b * x + b * t =
        a * ((x + b / (2 * a)) ^ 2 -
          ((b / (2 * a)) ^ 2 - b * t / a)) := by
    field_simp
    ring
  rw [hcomplete, hbranch]
  have hcancel :
      -b / (2 * a) + Real.sqrt ((b / (2 * a)) ^ 2 - b * t / a) +
        b / (2 * a) =
      Real.sqrt ((b / (2 * a)) ^ 2 - b * t / a) := by ring
  rw [hcancel, Real.sq_sqrt hdisc]
  ring

/-- The second branch printed in Appendix (A12) also solves the simplified
quadratic; selecting a physically admissible branch needs sign premises. -/
theorem appendix_A12_negative_branch_root
    (a b t x : ℝ)
    (ha : a ≠ 0)
    (hdisc : 0 ≤ (b / (2 * a)) ^ 2 - b * t / a)
    (hbranch : x = -b / (2 * a) -
      Real.sqrt ((b / (2 * a)) ^ 2 - b * t / a)) :
    a * x ^ 2 + b * x + b * t = 0 := by
  have hcomplete :
      a * x ^ 2 + b * x + b * t =
        a * ((x + b / (2 * a)) ^ 2 -
          ((b / (2 * a)) ^ 2 - b * t / a)) := by
    field_simp
    ring
  rw [hcomplete, hbranch]
  have hcancel :
      -b / (2 * a) - Real.sqrt ((b / (2 * a)) ^ 2 - b * t / a) +
        b / (2 * a) =
      -Real.sqrt ((b / (2 * a)) ^ 2 - b * t / a) := by ring
  rw [hcancel, neg_sq, Real.sq_sqrt hdisc]
  ring

/-- Under the sign premises stated after (A12), the minus branch cannot
represent the paper's positive melting-induced temperature drop. -/
theorem appendix_A12_negative_branch_excluded
    (a b t x : ℝ)
    (ha : 0 < a) (hb : 0 < b)
    (hbranch : x = -b / (2 * a) -
      Real.sqrt ((b / (2 * a)) ^ 2 - b * t / a)) :
    x < 0 := by
  have hcoef : 0 < b / (2 * a) := by positivity
  have hsqrt := Real.sqrt_nonneg ((b / (2 * a)) ^ 2 - b * t / a)
  have hnegcoef : -b / (2 * a) < 0 := by
    apply div_neg_of_neg_of_pos
    · exact neg_neg_of_pos hb
    · positivity
  rw [hbranch]
  linarith

/-- A negative freezing forcing makes the plus branch of (A12) positive,
provided the paper's positive density coefficient and quadratic factor. -/
theorem appendix_A12_positive_branch_admissible
    (a b t x : ℝ)
    (ha : 0 < a) (hb : 0 < b) (ht : t < 0)
    (hbranch : x = -b / (2 * a) +
      Real.sqrt ((b / (2 * a)) ^ 2 - b * t / a)) :
    0 < x := by
  have hcoef : 0 < b / (2 * a) := by positivity
  have hnegative : b * t / a < 0 := by
    apply div_neg_of_neg_of_pos
    · exact mul_neg_of_pos_of_neg hb ht
    · exact ha
  have hdisc : 0 ≤ (b / (2 * a)) ^ 2 - b * t / a := by
    nlinarith [sq_nonneg (b / (2 * a))]
  have hsqrt := Real.sqrt_nonneg ((b / (2 * a)) ^ 2 - b * t / a)
  have hsquare := Real.sq_sqrt hdisc
  have hnegcoef : -b / (2 * a) = -(b / (2 * a)) := by ring
  rw [hbranch]
  rw [hnegcoef]
  nlinarith

/-- Appendix (A10) from (A6) and the grounding-line overturning law (A9).
`densityScale = C ρ*` is nonzero. -/
theorem appendix_A10_from_overturning
    (q densityScale thermalExpansion saltContraction g1 referenceFreezing
      freezingSlope temperatureDrop salinityDrop : ℝ)
    (hdensityScale : densityScale ≠ 0)
    (hoverturning : q = densityScale *
      (saltContraction * salinityDrop - thermalExpansion * temperatureDrop))
    (hA6 : q * temperatureDrop +
      g1 * (referenceFreezing + temperatureDrop -
        freezingSlope * salinityDrop) = 0) :
    thermalExpansion * temperatureDrop ^ 2 -
      saltContraction * temperatureDrop * salinityDrop -
      (g1 / densityScale) *
        (referenceFreezing + temperatureDrop - freezingSlope * salinityDrop) = 0 := by
  rw [hoverturning] at hA6
  field_simp [hdensityScale]
  nlinarith [hA6]

/-- Appendix (A11) from (A7) and the same overturning law (A9). -/
theorem appendix_A11_from_overturning
    (q densityScale thermalExpansion saltContraction g2 upstreamSalinity
      referenceFreezing freezingSlope temperatureDrop salinityDrop : ℝ)
    (hdensityScale : densityScale ≠ 0)
    (hoverturning : q = densityScale *
      (saltContraction * salinityDrop - thermalExpansion * temperatureDrop))
    (hA7 : q * salinityDrop +
      g2 * (upstreamSalinity - salinityDrop) *
        (referenceFreezing + temperatureDrop -
          freezingSlope * salinityDrop) = 0) :
    -saltContraction * salinityDrop ^ 2 +
      thermalExpansion * temperatureDrop * salinityDrop -
      (g2 / densityScale) * (upstreamSalinity - salinityDrop) *
        (referenceFreezing + temperatureDrop -
          freezingSlope * salinityDrop) = 0 := by
  rw [hoverturning] at hA7
  field_simp [hdensityScale]
  nlinarith [hA7]

/-- The exact polynomial after inserting the approximated (A8) salinity
drop into (A10), before dropping the small `freezingSlope*s` term. -/
theorem appendix_A10_after_A8
    (densityScale thermalExpansion saltContraction g1 referenceFreezing
      freezingSlope s temperatureDrop : ℝ)
    (hA10 :
      thermalExpansion * temperatureDrop ^ 2 -
        saltContraction * temperatureDrop * (s * temperatureDrop) -
        (g1 / densityScale) *
          (referenceFreezing + temperatureDrop -
            freezingSlope * (s * temperatureDrop)) = 0) :
    (saltContraction * s - thermalExpansion) * temperatureDrop ^ 2 +
      (g1 / densityScale) *
        (referenceFreezing + temperatureDrop *
          (1 - freezingSlope * s)) = 0 := by
  nlinarith [hA10]

/-- The omitted term in the simplified quadratic preceding (A12) is exact.
Its size requires source-specific bounds on `a`, salinity and temperature. -/
theorem appendix_A12_omitted_term
    (densityScale thermalExpansion saltContraction g1 referenceFreezing
      freezingSlope s temperatureDrop : ℝ)
    (hA10afterA8 :
      (saltContraction * s - thermalExpansion) * temperatureDrop ^ 2 +
        (g1 / densityScale) *
          (referenceFreezing + temperatureDrop *
            (1 - freezingSlope * s)) = 0) :
    (saltContraction * s - thermalExpansion) * temperatureDrop ^ 2 +
      (g1 / densityScale) * (referenceFreezing + temperatureDrop) =
      (g1 / densityScale) * freezingSlope * s * temperatureDrop := by
  nlinarith [hA10afterA8]

/-- Source Appendix p. 14 defines `x = T₀ - T₁` and later prints
`T₁ = T₀ + x`. These two statements force `x = 0`; they are inconsistent
with the same page's assumed positive `x` for melting. This is a source
equation discrepancy, not a proof premise adopted by the model. -/
theorem appendix_temperature_reconstruction_printed_sign_forces_zero
    (upstreamTemperature temperature temperatureDrop : ℝ)
    (hdrop : temperatureDrop = upstreamTemperature - temperature)
    (hprinted : temperature = upstreamTemperature + temperatureDrop) :
    temperatureDrop = 0 := by
  linarith

/-- Reconstruction consistent with the source's own definition of `x`. -/
theorem appendix_temperature_reconstruction_corrected
    (upstreamTemperature temperature temperatureDrop : ℝ)
    (hdrop : temperatureDrop = upstreamTemperature - temperature) :
    temperature = upstreamTemperature - temperatureDrop := by
  linarith

/-- Main-text Eq. (10), with the domain restriction that at least one
distance to the grounding line or ice front is positive. -/
noncomputable def relativeGroundingDistance (groundingDistance frontDistance : ℝ) : ℝ :=
  groundingDistance / (groundingDistance + frontDistance)

/-- Eq. (10) places every nonnegative-distance shelf point in the unit
interval used by the box assignment rule (11). -/
theorem equation_10_relative_distance_in_unit_interval
    (groundingDistance frontDistance : ℝ)
    (hgrounding : 0 ≤ groundingDistance)
    (hfront : 0 ≤ frontDistance)
    (hsum : 0 < groundingDistance + frontDistance) :
    0 ≤ relativeGroundingDistance groundingDistance frontDistance ∧
      relativeGroundingDistance groundingDistance frontDistance ≤ 1 := by
  unfold relativeGroundingDistance
  constructor
  · exact div_nonneg hgrounding (le_of_lt hsum)
  · apply (div_le_iff₀ hsum).2
    linarith

/-- Appendix B defines equal-area ring radii by squared radius `i/n`.
This definition uses the half-circle approximation explicitly. -/
noncomputable def appendixBRadius (n i : ℝ) : ℝ := Real.sqrt (i / n)

theorem appendix_B_radius_square
    (n i : ℝ) (hn : 0 < n) (hi : 0 ≤ i) :
    appendixBRadius n i ^ 2 = i / n := by
  unfold appendixBRadius
  exact Real.sq_sqrt (div_nonneg hi (le_of_lt hn))

/-- Appendix B's half-circle ring from indices `i` to `i+1` has area
`π/(2n)`, independently of `i`, under its uniform radial geometry. -/
theorem appendix_B_equal_half_circle_ring_area
    (n i : ℝ) (hn : 0 < n) (hi : 0 ≤ i) :
    Real.pi / 2 *
      (appendixBRadius n (i + 1) ^ 2 - appendixBRadius n i ^ 2) =
    Real.pi / (2 * n) := by
  rw [appendix_B_radius_square n (i + 1) hn (by linarith),
      appendix_B_radius_square n i hn hi]
  field_simp
  ring

/-- Lower and upper edges of main-text Eq. (11), for a shelf with `n`
boxes and box index `k` counted from the grounding line. -/
noncomputable def equation11Lower (n k : ℝ) : ℝ :=
  1 - Real.sqrt ((n - k + 1) / n)

noncomputable def equation11Upper (n k : ℝ) : ℝ :=
  1 - Real.sqrt ((n - k) / n)

/-- A valid Eq. (11) box interval lies inside the relative-distance
domain and has its endpoints in the printed order. -/
theorem equation_11_box_interval_ordered
    (n k : ℝ) (hn : 0 < n) (hkmin : 1 ≤ k) (hkmax : k ≤ n) :
    0 ≤ equation11Lower n k ∧
      equation11Lower n k ≤ equation11Upper n k ∧
      equation11Upper n k ≤ 1 := by
  unfold equation11Lower equation11Upper
  have hlow_nonneg : 0 ≤ (n - k) / n := by
    apply div_nonneg
    · linarith
    · exact le_of_lt hn
  have hhigh_nonneg : 0 ≤ (n - k + 1) / n := by
    apply div_nonneg
    · linarith
    · exact le_of_lt hn
  have hhigh_le_one : (n - k + 1) / n ≤ 1 := by
    apply (div_le_iff₀ hn).2
    linarith
  have hlow_le_high : (n - k) / n ≤ (n - k + 1) / n := by
    apply (div_le_div_iff₀ hn hn).2
    nlinarith [sq_pos_of_pos hn]
  have hroot_le_one := Real.sqrt_le_sqrt hhigh_le_one
  have hroot_order := Real.sqrt_le_sqrt hlow_le_high
  have hroot_nonneg := Real.sqrt_nonneg ((n - k) / n)
  simp only [Real.sqrt_one] at hroot_le_one
  constructor
  · linarith
  constructor
  · linarith
  · linarith

/-- Adjacent Eq. (11) intervals share their algebraic boundary. -/
theorem equation_11_adjacent_box_edges (n k : ℝ) :
    equation11Upper n k = equation11Lower n (k + 1) := by
  unfold equation11Upper equation11Lower
  congr 1
  congr 1
  ring

/-- Main-text Eq. (6) follows from equal interface heat fluxes after
identifying density ratio `ν=ρᵢ/ρw` and latent scale `λ=L/cp`.
The equality of fluxes is a physical boundary condition, not a theorem
deduced from the bulk conservation equations. -/
theorem equation_6_from_interface_heat_flux
    (rhoWater rhoIce heatCapacity latentHeat nu lambda heatExchange
      boundaryTemperature waterTemperature melt : ℝ)
    (hwater : rhoWater ≠ 0) (hcapacity : heatCapacity ≠ 0)
    (hratio : rhoIce = nu * rhoWater)
    (hlatent : latentHeat = lambda * heatCapacity)
    (hflux : rhoWater * heatCapacity * heatExchange *
      (boundaryTemperature - waterTemperature) =
      -rhoIce * latentHeat * melt) :
    heatExchange * (boundaryTemperature - waterTemperature) =
      -nu * lambda * melt := by
  rw [hratio, hlatent] at hflux
  have hfactor : rhoWater * heatCapacity *
      (heatExchange * (boundaryTemperature - waterTemperature) +
        nu * lambda * melt) = 0 := by
    nlinarith [hflux]
  have hnonzero : rhoWater * heatCapacity ≠ 0 := mul_ne_zero hwater hcapacity
  have hsum := (mul_eq_zero.mp hfactor).resolve_left hnonzero
  linarith

/-- Main-text Eq. (7) follows analogously from equality of interface salt
fluxes under the stated ice-to-water density ratio. -/
theorem equation_7_from_interface_salt_flux
    (rhoWater rhoIce nu saltExchange boundarySalinity waterSalinity melt : ℝ)
    (hwater : rhoWater ≠ 0)
    (hratio : rhoIce = nu * rhoWater)
    (hflux : rhoWater * saltExchange *
      (boundarySalinity - waterSalinity) =
      -rhoIce * boundarySalinity * melt) :
    saltExchange * (boundarySalinity - waterSalinity) =
      -nu * boundarySalinity * melt := by
  rw [hratio] at hflux
  have hfactor : rhoWater *
      (saltExchange * (boundarySalinity - waterSalinity) +
        nu * boundarySalinity * melt) = 0 := by
    nlinarith [hflux]
  have hsum := (mul_eq_zero.mp hfactor).resolve_left hwater
  linarith

/-- Main-text Eq. (8) is an algebraic consequence of the effective heat
flux law and the *additional* approximation that the freezing relation (5)
uses ambient rather than boundary-layer salinity. -/
theorem equation_8_simplified_melt_from_heat_flux
    (effectiveExchange latentScale freezingSlope freezingIntercept
      pressureCoefficient pressure ambientSalinity boundaryTemperature
      waterTemperature melt : ℝ)
    (hlatent : latentScale ≠ 0)
    (hfreeze : boundaryTemperature =
      freezingSlope * ambientSalinity + freezingIntercept -
        pressureCoefficient * pressure)
    (hflux : effectiveExchange *
      (boundaryTemperature - waterTemperature) =
      -latentScale * melt) :
    melt = -effectiveExchange / latentScale *
      (freezingSlope * ambientSalinity + freezingIntercept -
        pressureCoefficient * pressure - waterTemperature) := by
  rw [hfreeze] at hflux
  field_simp [hlatent]
  nlinarith [hflux]

/-- Main-text Eq. (13) is Eq. (8) evaluated at each ice-grid cell.
The pressure, salinity and temperature fields may vary over the shelf;
the local effective interface-flux premise is kept explicit. -/
theorem equation_13_pointwise_melt_from_flux
    {Grid : Type*} (salinity pressure temperature melt : Grid → ℝ)
    (effectiveExchange latentScale freezingSlope freezingIntercept
      pressureCoefficient : ℝ)
    (hlatent : latentScale ≠ 0)
    (hflux : ∀ point : Grid,
      effectiveExchange *
        (freezingSlope * salinity point + freezingIntercept -
          pressureCoefficient * pressure point - temperature point) =
      -latentScale * melt point)
    (point : Grid) :
    melt point = -effectiveExchange / latentScale *
      (freezingSlope * salinity point + freezingIntercept -
        pressureCoefficient * pressure point - temperature point) := by
  exact equation_8_simplified_melt_from_heat_flux
    effectiveExchange latentScale freezingSlope freezingIntercept
    pressureCoefficient (pressure point) (salinity point)
    (freezingSlope * salinity point + freezingIntercept -
      pressureCoefficient * pressure point) (temperature point)
    (melt point) hlatent rfl (hflux point)

/-- The finite-cell interpretation of the spatial box average in Eq. (12).
The source's weighting and handling of empty boxes remain external choices. -/
noncomputable def equation12BoxMean {Grid : Type*}
    (cells : Finset Grid) (value : Grid → ℝ) : ℝ :=
  (∑ point ∈ cells, value point) / cells.card

/-- Eq. (12) preserves a constant temperature or salinity field on a
nonempty box, a basic consistency condition for any discretization. -/
theorem equation_12_constant_box_mean
    {Grid : Type*} (cells : Finset Grid) (constant : ℝ)
    (hne : cells.Nonempty) :
    equation12BoxMean cells (fun _ => constant) = constant := by
  have hcard : (cells.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hne
  simp [equation12BoxMean, Finset.sum_const, nsmul_eq_mul, hcard]

/-- The continuous expression *before* rounding in Eq. (9) lies between
one and the configured maximum when shelf and domain distances are valid.
The paper does not specify a tie-breaking convention for its `rd` operator. -/
theorem equation_9_pre_round_box_count_bounds
    (shelfMaxDistance domainMaxDistance maximumBoxes : ℝ)
    (hshelf : 0 ≤ shelfMaxDistance)
    (hdomain : 0 < domainMaxDistance)
    (hwithin : shelfMaxDistance ≤ domainMaxDistance)
    (hboxes : 1 ≤ maximumBoxes) :
    1 ≤ 1 + Real.sqrt (shelfMaxDistance / domainMaxDistance) *
      (maximumBoxes - 1) ∧
    1 + Real.sqrt (shelfMaxDistance / domainMaxDistance) *
      (maximumBoxes - 1) ≤ maximumBoxes := by
  have hratio_nonneg : 0 ≤ shelfMaxDistance / domainMaxDistance :=
    div_nonneg hshelf (le_of_lt hdomain)
  have hratio_le_one : shelfMaxDistance / domainMaxDistance ≤ 1 := by
    apply (div_le_iff₀ hdomain).2
    simpa using hwithin
  have hroot_nonneg := Real.sqrt_nonneg (shelfMaxDistance / domainMaxDistance)
  have hroot_le_one := Real.sqrt_le_sqrt hratio_le_one
  simp only [Real.sqrt_one] at hroot_le_one
  constructor
  · nlinarith
  · have hproduct : 0 ≤
        (maximumBoxes - 1) *
          (1 - Real.sqrt (shelfMaxDistance / domainMaxDistance)) := by
      exact mul_nonneg (by linarith) (by linarith)
    nlinarith

#print axioms overturning_from_linear_equation_of_state
#print axioms positive_overturning_from_density_contrast
#print axioms steady_heat_balance_residual
#print axioms steady_salt_balance_residual
#print axioms appendix_A8_approximation_error
#print axioms appendix_A8_relative_error
#print axioms appendix_A8_approximation_error_bound
#print axioms appendix_freezing_difference_substitution
#print axioms appendix_A6_from_heat_balance
#print axioms appendix_A7_from_salt_balance
#print axioms appendix_exact_salinity_drop
#print axioms appendix_A8_source_salinity_drop_error_bound
#print axioms appendix_A13_temperature_drop
#print axioms appendix_A12_positive_branch_root
#print axioms appendix_A12_negative_branch_root
#print axioms appendix_A12_negative_branch_excluded
#print axioms appendix_A12_positive_branch_admissible
#print axioms appendix_A10_from_overturning
#print axioms appendix_A11_from_overturning
#print axioms appendix_A10_after_A8
#print axioms appendix_A12_omitted_term
#print axioms appendix_temperature_reconstruction_printed_sign_forces_zero
#print axioms appendix_temperature_reconstruction_corrected
#print axioms equation_10_relative_distance_in_unit_interval
#print axioms appendix_B_radius_square
#print axioms appendix_B_equal_half_circle_ring_area
#print axioms equation_11_box_interval_ordered
#print axioms equation_11_adjacent_box_edges
#print axioms equation_6_from_interface_heat_flux
#print axioms equation_7_from_interface_salt_flux
#print axioms equation_8_simplified_melt_from_heat_flux
#print axioms equation_13_pointwise_melt_from_flux
#print axioms equation_12_constant_box_mean
#print axioms equation_9_pre_round_box_count_bounds

end GeoLean.Dynamics.PICOBoxBalance
