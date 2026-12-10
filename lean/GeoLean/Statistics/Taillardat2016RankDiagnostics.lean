import GeoLean.Statistics.FiniteRankDiagnostics

/-!
# Taillardat et al. (2016), rank/PIT diagnostic algebra

Physical page 6, printed page 2380, Eqs. (5)--(6), defines discrepancy and
normalized entropy for frequencies on `K + 1` rank classes. This module
records those formulas and their finite-algebra consequences. It does not
assert that observed forecasts are calibrated, that ranks are independent,
or that any published histogram has been replayed.
-/

namespace GeoLean.Statistics.Taillardat2016RankDiagnostics

open scoped BigOperators

open FiniteRankDiagnostics

noncomputable section

/-- Eq. (5): L1 discrepancy of rank frequencies from the uniform law. -/
def rankDiscrepancy {K : ℕ} (f : Fin (K + 1) → ℝ) : ℝ :=
  FiniteRankDiagnostics.discrepancy f

/-- Eq. (6): entropy of rank frequencies normalized by `log (K + 1)`. -/
def rankNormalizedEntropy {K : ℕ} (f : Fin (K + 1) → ℝ) : ℝ :=
  FiniteRankDiagnostics.normalizedEntropy f

theorem rankDiscrepancy_eq_source_sum {K : ℕ} (f : Fin (K + 1) → ℝ) :
    rankDiscrepancy f = ∑ i, |f i - 1 / ((K + 1 : ℕ) : ℝ)| := by
  simp [rankDiscrepancy, FiniteRankDiagnostics.discrepancy, uniformFrequency]

theorem rankNormalizedEntropy_eq_source_sum {K : ℕ} (f : Fin (K + 1) → ℝ) :
    rankNormalizedEntropy f =
      -(∑ i, f i * Real.log (f i)) / Real.log ((K + 1 : ℕ) : ℝ) := by
  simpa [rankNormalizedEntropy] using
    (FiniteRankDiagnostics.normalizedEntropy_eq_neg_sum_mul_log_div f)

/-- The continuous zero-frequency convention used in Eq. (6). -/
theorem zero_frequency_term : Real.negMulLog 0 = 0 :=
  Real.negMulLog_zero

theorem eq5_discrepancy_nonneg {K : ℕ} (f : Fin (K + 1) → ℝ) :
    0 ≤ rankDiscrepancy f :=
  FiniteRankDiagnostics.discrepancy_nonneg f

theorem eq5_discrepancy_eq_zero_iff_uniform {K : ℕ} (f : Fin (K + 1) → ℝ) :
    rankDiscrepancy f = 0 ↔ f = FiniteRankDiagnostics.uniform :=
  FiniteRankDiagnostics.discrepancy_eq_zero_iff f

theorem eq5_discrepancy_le_two {K : ℕ} {f : Fin (K + 1) → ℝ}
    (hf : f ∈ stdSimplex ℝ (Fin (K + 1))) : rankDiscrepancy f ≤ 2 :=
  FiniteRankDiagnostics.discrepancy_le_two hf

theorem eq5_discrepancy_mem_Icc {K : ℕ} {f : Fin (K + 1) → ℝ}
    (hf : f ∈ stdSimplex ℝ (Fin (K + 1))) :
    rankDiscrepancy f ∈ Set.Icc (0 : ℝ) 2 :=
  FiniteRankDiagnostics.discrepancy_mem_Icc hf

theorem eq6_log_denominator_pos {K : ℕ} (hK : 0 < K) :
    0 < Real.log ((K + 1 : ℕ) : ℝ) := by
  apply Real.log_pos
  exact_mod_cast (Nat.add_lt_add_right hK 1)

theorem eq6_normalizedEntropy_nonneg {K : ℕ} {f : Fin (K + 1) → ℝ}
    (hf : f ∈ stdSimplex ℝ (Fin (K + 1))) (hK : 0 < K) :
    0 ≤ rankNormalizedEntropy f := by
  apply FiniteRankDiagnostics.normalizedEntropy_nonneg hf
  simpa using Nat.add_lt_add_right hK 1

theorem eq6_normalizedEntropy_le_one {K : ℕ} {f : Fin (K + 1) → ℝ}
    (hf : f ∈ stdSimplex ℝ (Fin (K + 1))) (hK : 0 < K) :
    rankNormalizedEntropy f ≤ 1 := by
  apply FiniteRankDiagnostics.normalizedEntropy_le_one hf
  simpa using Nat.add_lt_add_right hK 1

theorem eq6_normalizedEntropy_mem_Icc {K : ℕ} {f : Fin (K + 1) → ℝ}
    (hf : f ∈ stdSimplex ℝ (Fin (K + 1))) (hK : 0 < K) :
    rankNormalizedEntropy f ∈ Set.Icc (0 : ℝ) 1 := by
  apply FiniteRankDiagnostics.normalizedEntropy_mem_Icc hf
  simpa using Nat.add_lt_add_right hK 1

theorem eq6_normalizedEntropy_pointMass {K : ℕ} (hK : 0 < K) (i : Fin (K + 1)) :
    rankNormalizedEntropy (FiniteRankDiagnostics.pointMass i) = 0 := by
  apply FiniteRankDiagnostics.normalizedEntropy_pointMass
  simpa using Nat.add_lt_add_right hK 1

theorem eq6_normalizedEntropy_uniform {K : ℕ} (hK : 0 < K) :
    rankNormalizedEntropy (FiniteRankDiagnostics.uniform : Fin (K + 1) → ℝ) = 1 := by
  apply FiniteRankDiagnostics.normalizedEntropy_uniform
  simpa using Nat.add_lt_add_right hK 1

theorem eq6_normalizedEntropy_eq_zero_iff_pointMass {K : ℕ}
    {f : Fin (K + 1) → ℝ} (hf : f ∈ stdSimplex ℝ (Fin (K + 1))) (hK : 0 < K) :
    rankNormalizedEntropy f = 0 ↔ ∃ i, f = FiniteRankDiagnostics.pointMass i := by
  apply FiniteRankDiagnostics.normalizedEntropy_eq_zero_iff hf
  simpa using Nat.add_lt_add_right hK 1

theorem eq6_normalizedEntropy_eq_one_iff_uniform {K : ℕ}
    {f : Fin (K + 1) → ℝ} (hf : f ∈ stdSimplex ℝ (Fin (K + 1))) (hK : 0 < K) :
    rankNormalizedEntropy f = 1 ↔ f = FiniteRankDiagnostics.uniform := by
  apply FiniteRankDiagnostics.normalizedEntropy_eq_one_iff_uniform hf
  simpa using Nat.add_lt_add_right hK 1

end

end GeoLean.Statistics.Taillardat2016RankDiagnostics
