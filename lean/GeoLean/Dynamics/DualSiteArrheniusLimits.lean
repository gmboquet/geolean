import GeoLean.Dynamics.DualSiteIsostericDerivative

/-!
# Exact regime limits of the dual-site Arrhenius closure

Source: Hu et al. (2023), dual-site Langmuir model, DOI
`10.1007/s40789-023-00629-x`, physical page 5, Eqs. (5)--(7), original PDF
SHA256 `8b491d150a85fad7a27436ea46b6e5c91eecde82e3426f131bca9256ba5d058a`.
The imported closure is `arrhenius A E R T = A * exp (-E / (R * T))`.

For positive `R`, the high-temperature mathematical limit is `A`.  For
positive `E` and `R`, the limit as temperature approaches zero from the right
is zero.  The temperature domains are made explicit by `atTop` and
`nhdsWithin 0 (Ioi 0)` respectively.

These are exact limits of the stated formula only.  The empirical regime in
the source is only 40--100 °C; these theorems make no claim about physical
experimental extrapolation, excess adsorption, or behavior outside that
empirical regime.
-/

namespace GeoLean.Dynamics.DualSiteArrheniusLimits

open Filter Set
open GeoLean.Dynamics.DualSiteIsostericDerivative (arrhenius)

/-- For positive `R`, the Arrhenius exponent tends to zero as `T → +∞`.
No sign hypothesis on `E` is needed for this supporting limit. -/
theorem tendsto_arrheniusExponent_atTop (E R : ℝ)
    (gasConstantPositive : 0 < R) :
    Tendsto (fun T : ℝ => -E / (R * T)) atTop (nhds 0) := by
  have denominatorDiverges : Tendsto (fun T : ℝ => R * T) atTop atTop :=
    tendsto_id.const_mul_atTop gasConstantPositive
  have inverseToZero : Tendsto (fun T : ℝ => (R * T)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp denominatorDiverges
  simpa only [div_eq_mul_inv, mul_zero] using inverseToZero.const_mul (-E)

/-- For positive `R`, `arrhenius A E R T` tends to `A` as `T → +∞`. -/
theorem tendsto_arrhenius_atTop (A E R : ℝ)
    (gasConstantPositive : 0 < R) :
    Tendsto (fun T : ℝ => arrhenius A E R T) atTop (nhds A) := by
  have exponentToZero := tendsto_arrheniusExponent_atTop E R gasConstantPositive
  have exponentialToOne :
      Tendsto (fun T : ℝ => Real.exp (-E / (R * T))) atTop (nhds 1) := by
    simpa using Real.continuous_exp.continuousAt.tendsto.comp exponentToZero
  unfold arrhenius
  simpa using exponentialToOne.const_mul A

/-- For positive `E` and `R`, the Arrhenius exponent tends to `-∞` as
`T → 0` from the right. -/
theorem tendsto_arrheniusExponent_zero_right (E R : ℝ)
    (energyPositive : 0 < E) (gasConstantPositive : 0 < R) :
    Tendsto (fun T : ℝ => -E / (R * T)) (nhdsWithin 0 (Ioi 0)) atBot := by
  have coefficientNegative : -E / R < 0 :=
    div_neg_of_neg_of_pos (neg_neg_iff_pos.mpr energyPositive) gasConstantPositive
  have scaledInverseDiverges :
      Tendsto (fun T : ℝ => (-E / R) * T⁻¹) (nhdsWithin 0 (Ioi 0)) atBot :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop_of_neg coefficientNegative
  simpa only [div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_comm, mul_left_comm] using
    scaledInverseDiverges

/-- For positive `E` and `R`, `arrhenius A E R T` tends to zero as
`T → 0` from the right. -/
theorem tendsto_arrhenius_zero_right (A E R : ℝ)
    (energyPositive : 0 < E) (gasConstantPositive : 0 < R) :
    Tendsto (fun T : ℝ => arrhenius A E R T) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
  have exponentToNegInfinity :=
    tendsto_arrheniusExponent_zero_right E R energyPositive gasConstantPositive
  have exponentialToZero :
      Tendsto (fun T : ℝ => Real.exp (-E / (R * T)))
        (nhdsWithin 0 (Ioi 0)) (nhds 0) :=
    Real.tendsto_exp_atBot.comp exponentToNegInfinity
  unfold arrhenius
  simpa using exponentialToZero.const_mul A

#print axioms tendsto_arrheniusExponent_atTop
#print axioms tendsto_arrhenius_atTop
#print axioms tendsto_arrheniusExponent_zero_right
#print axioms tendsto_arrhenius_zero_right

end GeoLean.Dynamics.DualSiteArrheniusLimits
