import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Exponential soil-carbon depth profile

Fowler et al., Scientific Reports 13, 2242 (2023), DOI
10.1038/s41598-023-29289-2, physical page 5, Eq. (4), prescribes
`SOC(d) = SOC∞ + (SOC₀ - SOC∞) * exp (-d * k)`.

The paper reuses `k`: in Eq. (1) it is the dimensionless van Bemmelen factor,
whereas in Eq. (4) it is a depth-decay rate whose units are inverse length.
This module names only the latter `decayRate`; it does not identify it with the
van Bemmelen factor. Depth and `decayRate` must use consistent length units so
that their product is dimensionless. The two SOC parameters must use a common
concentration unit.

Only mathematical consequences of the prescribed profile are proved here. The
main article does not print fitted numerical values for `socSurface`,
`socInfinity`, or `decayRate`, so no numerical fit, observational accuracy, or
Scenario 2 replay is claimed. Eqs. (6)-(7) are outside this module. The Table 2,
Figure 2, and page-5 profile-description discrepancies remain source blockers.
-/

namespace GeoLean.Dynamics.SoilCarbonDepthProfile

open Filter Set
open scoped Topology

/-- Source-faithful Eq. (4), with the Eq. (4) decay constant renamed to
`decayRate` to keep it distinct from Eq. (1)'s van Bemmelen factor. -/
noncomputable def socProfile
    (socSurface socInfinity decayRate depth : ℝ) : ℝ :=
  socInfinity + (socSurface - socInfinity) * Real.exp (-(depth * decayRate))

/-- At zero depth the prescribed profile is exactly the surface value. -/
theorem socProfile_at_zero (socSurface socInfinity decayRate : ℝ) :
    socProfile socSurface socInfinity decayRate 0 = socSurface := by
  simp [socProfile]

/-- The deviation from the asymptote is the exponentially damped surface
contrast. -/
theorem socProfile_sub_infinity
    (socSurface socInfinity decayRate depth : ℝ) :
    socProfile socSurface socInfinity decayRate depth - socInfinity =
      (socSurface - socInfinity) * Real.exp (-(depth * decayRate)) := by
  unfold socProfile
  ring

/-- On nonnegative depths with positive decay rate, the exponential factor is
positive and at most one. -/
theorem exponential_factor_pos_and_le_one
    {decayRate depth : ℝ}
    (depthNonnegative : 0 ≤ depth) (decayRatePositive : 0 < decayRate) :
    0 < Real.exp (-(depth * decayRate)) ∧
      Real.exp (-(depth * decayRate)) ≤ 1 := by
  refine ⟨Real.exp_pos _, ?_⟩
  have exponentNonpositive : -(depth * decayRate) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg depthNonnegative decayRatePositive.le)
  simpa only [Real.exp_zero] using Real.exp_le_exp.mpr exponentNonpositive

/-- If the asymptote is no greater than the surface value, the profile remains
between those endpoints on the nonnegative-depth domain. -/
theorem socProfile_bounds_of_infinity_le_surface
    {socSurface socInfinity decayRate depth : ℝ}
    (depthNonnegative : 0 ≤ depth) (decayRatePositive : 0 < decayRate)
    (endpointOrder : socInfinity ≤ socSurface) :
    socInfinity ≤ socProfile socSurface socInfinity decayRate depth ∧
      socProfile socSurface socInfinity decayRate depth ≤ socSurface := by
  obtain ⟨factorPositive, factorLeOne⟩ :=
    exponential_factor_pos_and_le_one depthNonnegative decayRatePositive
  have contrastNonnegative : 0 ≤ socSurface - socInfinity :=
    sub_nonneg.mpr endpointOrder
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg contrastNonnegative factorPositive.le)
  · calc
      socProfile socSurface socInfinity decayRate depth
          ≤ socInfinity + (socSurface - socInfinity) * 1 :=
        add_le_add_left
          (mul_le_mul_of_nonneg_left factorLeOne contrastNonnegative) _
      _ = socSurface := by ring

/-- If the surface value is no greater than the asymptote, the profile remains
between those endpoints on the nonnegative-depth domain. -/
theorem socProfile_bounds_of_surface_le_infinity
    {socSurface socInfinity decayRate depth : ℝ}
    (depthNonnegative : 0 ≤ depth) (decayRatePositive : 0 < decayRate)
    (endpointOrder : socSurface ≤ socInfinity) :
    socSurface ≤ socProfile socSurface socInfinity decayRate depth ∧
      socProfile socSurface socInfinity decayRate depth ≤ socInfinity := by
  obtain ⟨factorPositive, factorLeOne⟩ :=
    exponential_factor_pos_and_le_one depthNonnegative decayRatePositive
  have contrastNonpositive : socSurface - socInfinity ≤ 0 :=
    sub_nonpos.mpr endpointOrder
  constructor
  · calc
      socSurface = socInfinity + (socSurface - socInfinity) * 1 := by ring
      _ ≤ socProfile socSurface socInfinity decayRate depth :=
        add_le_add_left
          (mul_le_mul_of_nonpos_left factorLeOne contrastNonpositive) _
  · exact add_le_of_nonpos_right
      (mul_nonpos_of_nonpos_of_nonneg contrastNonpositive factorPositive.le)

/-- Without choosing an endpoint ordering, Eq. (4) is bounded by the minimum
and maximum of its surface and asymptotic values. -/
theorem socProfile_mem_endpoint_Icc
    {socSurface socInfinity decayRate depth : ℝ}
    (depthNonnegative : 0 ≤ depth) (decayRatePositive : 0 < decayRate) :
    socProfile socSurface socInfinity decayRate depth ∈
      Icc (min socSurface socInfinity) (max socSurface socInfinity) := by
  rcases le_total socSurface socInfinity with endpointOrder | endpointOrder
  · rw [min_eq_left endpointOrder, max_eq_right endpointOrder]
    exact socProfile_bounds_of_surface_le_infinity
      depthNonnegative decayRatePositive endpointOrder
  · rw [min_eq_right endpointOrder, max_eq_left endpointOrder]
    exact socProfile_bounds_of_infinity_le_surface
      depthNonnegative decayRatePositive endpointOrder

/-- With asymptote no greater than surface value, Eq. (4) is nonincreasing on
nonnegative depths. -/
theorem socProfile_antitoneOn_of_infinity_le_surface
    {socSurface socInfinity decayRate : ℝ}
    (decayRatePositive : 0 < decayRate)
    (endpointOrder : socInfinity ≤ socSurface) :
    AntitoneOn (socProfile socSurface socInfinity decayRate) (Ici 0) := by
  intro first _ second _ depthOrder
  have factorOrder :
      Real.exp (-(second * decayRate)) ≤ Real.exp (-(first * decayRate)) :=
    Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right depthOrder decayRatePositive.le))
  exact add_le_add_left
    (mul_le_mul_of_nonneg_left factorOrder (sub_nonneg.mpr endpointOrder)) _

/-- With surface value no greater than the asymptote, Eq. (4) is nondecreasing
on nonnegative depths. -/
theorem socProfile_monotoneOn_of_surface_le_infinity
    {socSurface socInfinity decayRate : ℝ}
    (decayRatePositive : 0 < decayRate)
    (endpointOrder : socSurface ≤ socInfinity) :
    MonotoneOn (socProfile socSurface socInfinity decayRate) (Ici 0) := by
  intro first _ second _ depthOrder
  have factorOrder :
      Real.exp (-(second * decayRate)) ≤ Real.exp (-(first * decayRate)) :=
    Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right depthOrder decayRatePositive.le))
  exact add_le_add_left
    (mul_le_mul_of_nonpos_left factorOrder (sub_nonpos.mpr endpointOrder)) _

/-- For positive decay rate, the prescribed profile approaches its asymptotic
SOC value as depth tends to infinity. -/
theorem tendsto_socProfile_atTop
    {socSurface socInfinity decayRate : ℝ}
    (decayRatePositive : 0 < decayRate) :
    Tendsto (socProfile socSurface socInfinity decayRate) atTop (𝓝 socInfinity) := by
  have scaledDepth : Tendsto (fun depth : ℝ => decayRate * depth) atTop atTop :=
    Tendsto.const_mul_atTop decayRatePositive tendsto_id
  have exponential :
      Tendsto (fun depth : ℝ => Real.exp (-(decayRate * depth))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp scaledDepth)
  have constant : Tendsto (fun _ : ℝ => socInfinity) atTop (𝓝 socInfinity) :=
    tendsto_const_nhds
  have result := constant.add (exponential.const_mul (socSurface - socInfinity))
  simpa only [socProfile, mul_zero, add_zero, mul_comm decayRate] using result

#print axioms socProfile_at_zero
#print axioms socProfile_sub_infinity
#print axioms exponential_factor_pos_and_le_one
#print axioms socProfile_bounds_of_infinity_le_surface
#print axioms socProfile_bounds_of_surface_le_infinity
#print axioms socProfile_mem_endpoint_Icc
#print axioms socProfile_antitoneOn_of_infinity_le_surface
#print axioms socProfile_monotoneOn_of_surface_le_infinity
#print axioms tendsto_socProfile_atTop

end GeoLean.Dynamics.SoilCarbonDepthProfile
