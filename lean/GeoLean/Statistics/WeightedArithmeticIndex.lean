import GeoLean.Statistics.NormalizedDeparture

/-!
# Weighted arithmetic water-quality index

Reusable algebra for inverse-standard weights, normalized departures and the
particular subindex/aggregate expression printed by Patel et al. (2023),
DOI `10.3390/w15193512`, physical page 5, Eqs. (1)–(5).

The source prints `SI_i = (∑ W_i Q_i) / (∑ W_i)` and then
`WQI = ∑ SI_i`.  Thus every printed `SI_i` has the same value and the outer
sum multiplies that value by the number of parameters.  These definitions keep
that expression distinct from the conventional single weighted average.
No factor of 100 is inserted into the source's Eq. (3).
-/

namespace GeoLean.Statistics.WeightedArithmeticIndex

open scoped BigOperators

variable {Index : Type*} [Fintype Index]

/-- Equation (2): the reciprocal of the sum of reciprocal standards. -/
noncomputable def normalizationConstant (standard : Index → ℝ) : ℝ :=
  (∑ i, (standard i)⁻¹)⁻¹

/-- Equation (1): the inverse-standard unit weight with constant `K`. -/
noncomputable def unitWeight (K standard : ℝ) : ℝ := K / standard

/-- Equation (3): the source's quality rating, with no additional factor 100. -/
noncomputable def qualityRating (observed ideal standard : ℝ) : ℝ :=
  NormalizedDeparture.departure observed ideal standard

/-- The first line of Eq. (5), exactly as printed.  Its value is independent
of the nominal subindex `i`.  Eq. (4) is handled by `ph_qualityRating`. -/
noncomputable def printedSubindex (weight quality : Index → ℝ) : ℝ :=
  (∑ i, weight i * quality i) / (∑ i, weight i)

/-- The second line of Eq. (5): sum the common printed subindex once per
parameter. -/
noncomputable def printedWqi (weight quality : Index → ℝ) : ℝ :=
  ∑ _i : Index, printedSubindex weight quality

/-- Eqs. (1)–(2) make the unit weights sum to one whenever the reciprocal
standard sum is nonzero. -/
theorem unitWeights_sum (standard : Index → ℝ)
    (hsum : (∑ i, (standard i)⁻¹) ≠ 0) :
    (∑ i, unitWeight (normalizationConstant standard) (standard i)) = 1 := by
  simp only [unitWeight, normalizationConstant, div_eq_mul_inv]
  rw [← Finset.mul_sum]
  exact inv_mul_cancel₀ hsum

/-- Under normalized weights, the first line of Eq. (5) is the ordinary
weighted sum. -/
theorem printedSubindex_of_weights_sum_one (weight quality : Index → ℝ)
    (hweights : (∑ i, weight i) = 1) :
    printedSubindex weight quality = ∑ i, weight i * quality i := by
  simp [printedSubindex, hweights]

/-- The two printed lines of Eq. (5) multiply their common subindex by the
number of parameters. -/
theorem printedWqi_eq_card (weight quality : Index → ℝ) :
    printedWqi weight quality =
      (Fintype.card Index : ℝ) * printedSubindex weight quality := by
  simp [printedWqi, nsmul_eq_mul]

/-- With Eqs. (1)–(2), the full printed Eq. (5) is the parameter count times
the weighted sum, not merely that weighted sum. -/
theorem printedWqi_normalized_weights (standard quality : Index → ℝ)
    (hsum : (∑ i, (standard i)⁻¹) ≠ 0) :
    printedWqi
      (fun i => unitWeight (normalizationConstant standard) (standard i)) quality =
      (Fintype.card Index : ℝ) *
        ∑ i, unitWeight (normalizationConstant standard) (standard i) * quality i := by
  rw [printedWqi_eq_card, printedSubindex_of_weights_sum_one _ _ (unitWeights_sum standard hsum)]

/-- A weighted mean of qualities in `[0,1]` is also in `[0,1]` when weights
are nonnegative and their sum is positive. -/
theorem printedSubindex_mem_Icc (weight quality : Index → ℝ)
    (hweight : ∀ i, 0 ≤ weight i) (hsum : 0 < ∑ i, weight i)
    (hquality : ∀ i, quality i ∈ Set.Icc 0 1) :
    printedSubindex weight quality ∈ Set.Icc 0 1 := by
  have hnonnegative : 0 ≤ ∑ i, weight i * quality i := by
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hweight i) (hquality i).1
  have hle : (∑ i, weight i * quality i) ≤ ∑ i, weight i := by
    calc
      (∑ i, weight i * quality i) ≤ ∑ i, weight i * 1 := by
        exact Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (hquality i).2 (hweight i)
      _ = ∑ i, weight i := by simp
  exact ⟨div_nonneg hnonnegative hsum.le, (div_le_one hsum).2 hle⟩

/-- At the ideal concentration the quality rating is zero. -/
theorem qualityRating_ideal (ideal standard : ℝ) :
    qualityRating ideal ideal standard = 0 := by
  simp [qualityRating, NormalizedDeparture.departure]

/-- At the standard concentration the quality rating is one, provided the
standard differs from the ideal. -/
theorem qualityRating_standard (ideal standard : ℝ) (hstandard : standard ≠ ideal) :
    qualityRating standard ideal standard = 1 := by
  simp [qualityRating, NormalizedDeparture.departure, sub_ne_zero.mpr hstandard]

/-- The zero-ideal case used for every non-pH parameter in Table 1. -/
theorem qualityRating_zero_ideal (observed standard : ℝ) :
    qualityRating observed 0 standard = observed / standard := by
  simp [qualityRating, NormalizedDeparture.departure]

/-- Equation (4) is Eq. (3) specialized to ideal pH seven. -/
theorem ph_qualityRating (observed standard : ℝ) :
    qualityRating observed 7 standard = (observed - 7) / (standard - 7) := rfl

/-- For standards above the ideal, the printed rating strictly increases with
observed concentration. -/
theorem qualityRating_strictMono (observed₁ observed₂ ideal standard : ℝ)
    (hregime : ideal < standard) (hobserved : observed₁ < observed₂) :
    qualityRating observed₁ ideal standard < qualityRating observed₂ ideal standard := by
  unfold qualityRating NormalizedDeparture.departure
  rw [div_lt_div_iff_of_pos_right (sub_pos.mpr hregime)]
  linarith

#print axioms normalizationConstant
#print axioms unitWeight
#print axioms qualityRating
#print axioms printedSubindex
#print axioms printedWqi
#print axioms unitWeights_sum
#print axioms printedSubindex_of_weights_sum_one
#print axioms printedWqi_eq_card
#print axioms printedWqi_normalized_weights
#print axioms printedSubindex_mem_Icc
#print axioms qualityRating_ideal
#print axioms qualityRating_standard
#print axioms qualityRating_zero_ideal
#print axioms ph_qualityRating
#print axioms qualityRating_strictMono

end GeoLean.Statistics.WeightedArithmeticIndex
