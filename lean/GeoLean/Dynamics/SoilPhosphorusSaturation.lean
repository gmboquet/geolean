import Mathlib.Tactic

/-!
# Soil phosphorus saturation and storage-capacity algebra

Nair, *Soil phosphorus saturation ratio for risk assessment in land use
systems*, Frontiers in Environmental Science 2, article 6 (2014), DOI
`10.3389/fenvs.2014.00006`; original PDF SHA-256
`fc4a37a44461049b76c9ac4410a124ad4b147e65aa9f530006ce04df751e2dab`.
The source anchors are physical page 1, Eq. (1), and physical page 3, Eq. (2).

For Eq. (1), `P` and `M = [Fe+Al]` denote oxalate-extractable molar amounts
or molar concentrations on one common soil-mass basis. Thus their ratio is
dimensionless, `alpha` is the source's dimensionless empirical correction,
and multiplication by `100` expresses DPS as a percentage. Lean's total
division is guarded by an explicit nonzero-denominator premise in the general
algebra theorem. The simplified `PSR_OX = P / M` uses the same common molar
basis and is not interchangeable with other extractant or correction
conventions.

Eq. (2) is retained exactly in the order `(T - S) * M * 31`, where `T` is
Threshold PSR and `S` is Soil PSR. The real scalar `31` preserves the printed
factor in `31 mg kg^-1`; it does not supply the source's missing unit or
conversion basis for `M`. Consequently this module proves only conditional
real algebra. It does not certify Eq. (2) dimensions, universal thresholds,
Table 1 or Figure 1 replay, isotherms, transport, or environmental risk.
-/

namespace GeoLean.Dynamics.SoilPhosphorusSaturation

/-- Eq. (1): oxalate degree of phosphorus saturation in percent. The physical
interpretation requires `P` and `M` on a common molar/soil-mass basis. -/
noncomputable def dpsOx (alpha P M : ℝ) : ℝ := 100 * (P / (alpha * M))

/-- Simplified oxalate phosphorus saturation ratio, on the same common
molar/soil-mass basis as `dpsOx`. -/
noncomputable def psrOx (P M : ℝ) : ℝ := P / M

/-- Eq. (2), preserving the printed threshold-minus-soil order and factor 31.
No dimensional interpretation of the real scalar result is inferred. -/
def spsc (T S M : ℝ) : ℝ := (T - S) * M * 31

/-- Multiplication by the nonzero denominator cancels the division in Eq. (1). -/
theorem dpsOx_mul_denominator (alpha P M : ℝ)
    (denominatorNonzero : alpha * M ≠ 0) :
    dpsOx alpha P M * (alpha * M) = 100 * P := by
  unfold dpsOx
  calc
    100 * (P / (alpha * M)) * (alpha * M) =
        100 * ((P / (alpha * M)) * (alpha * M)) := by ring
    _ = 100 * P := by rw [div_mul_cancel₀ _ denominatorNonzero]

/-- With `alpha = 1` and nonzero `M`, Eq. (1) is exactly 100 times the
simplified ratio `PSR_OX = P / M`. The nonzero premise is the physical domain
condition, although this particular simplification also holds for total
division at zero. -/
theorem dpsOx_alpha_one (P M : ℝ) (_MNonzero : M ≠ 0) :
    dpsOx 1 P M = 100 * psrOx P M := by
  simp [dpsOx, psrOx]

/-- The usual positive-`alpha`, positive-`M`, nonnegative-`P` physical branch
has nonnegative DPS. -/
theorem dpsOx_nonneg {alpha P M : ℝ}
    (PNonnegative : 0 ≤ P) (alphaPositive : 0 < alpha) (MPositive : 0 < M) :
    0 ≤ dpsOx alpha P M := by
  exact mul_nonneg (by norm_num)
    (div_nonneg PNonnegative (mul_pos alphaPositive MPositive).le)

/-- For positive `M`, Soil PSR below Threshold PSR gives positive SPSC. -/
theorem spsc_pos_of_soil_lt_threshold {T S M : ℝ}
    (MPositive : 0 < M) (soilBelowThreshold : S < T) :
    0 < spsc T S M := by
  exact mul_pos (mul_pos (sub_pos.mpr soilBelowThreshold) MPositive) (by norm_num)

/-- For positive `M`, Soil PSR equal to Threshold PSR gives zero SPSC. The
positive premise belongs to the common physical sign branch; zero also holds
algebraically without it. -/
theorem spsc_zero_of_soil_eq_threshold {T S M : ℝ}
    (_MPositive : 0 < M) (soilAtThreshold : S = T) :
    spsc T S M = 0 := by
  simp [spsc, soilAtThreshold]

/-- For positive `M`, Soil PSR above Threshold PSR gives negative SPSC. -/
theorem spsc_neg_of_threshold_lt_soil {T S M : ℝ}
    (MPositive : 0 < M) (soilAboveThreshold : T < S) :
    spsc T S M < 0 := by
  exact mul_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (sub_neg.mpr soilAboveThreshold) MPositive) (by norm_num)

/-- For fixed Threshold PSR and positive `M`, SPSC strictly decreases as Soil
PSR increases. -/
theorem spsc_strictAnti_soil (T M : ℝ) (MPositive : 0 < M) :
    StrictAnti (fun S : ℝ => spsc T S M) := by
  intro lowerSoil upperSoil soilOrder
  exact mul_lt_mul_of_pos_right
    (mul_lt_mul_of_pos_right (sub_lt_sub_left soilOrder T) MPositive) (by norm_num)

#print axioms dpsOx
#print axioms psrOx
#print axioms spsc
#print axioms dpsOx_mul_denominator
#print axioms dpsOx_alpha_one
#print axioms dpsOx_nonneg
#print axioms spsc_pos_of_soil_lt_threshold
#print axioms spsc_zero_of_soil_eq_threshold
#print axioms spsc_neg_of_threshold_lt_soil
#print axioms spsc_strictAnti_soil

end GeoLean.Dynamics.SoilPhosphorusSaturation
