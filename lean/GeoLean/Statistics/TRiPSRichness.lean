import Mathlib

/-!
# Integer-domain binomial richness likelihood

The observed richness is a natural number and the candidate true richness is
also a natural number.  No continuous relaxation or claim about a maximizer of
`N / p` is made here.
-/

namespace GeoLean.Statistics.TRiPSRichness

open scoped BigOperators

/-- Binomial likelihood of `observed` sampled species among `trueRichness`. -/
def binomialRichnessLikelihood (p : ℝ) (observed trueRichness : ℕ) : ℝ :=
  (trueRichness.choose observed : ℝ) * p ^ observed *
    (1 - p) ^ (trueRichness - observed)

lemma binomialRichnessLikelihood_nonneg {p : ℝ}
    (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (observed trueRichness : ℕ) :
    0 ≤ binomialRichnessLikelihood p observed trueRichness := by
  unfold binomialRichnessLikelihood
  exact mul_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp₀ _))
    (pow_nonneg (sub_nonneg.mpr hp₁) _)

lemma binomialRichnessLikelihood_pos {p : ℝ}
    (hp₀ : 0 < p) (hp₁ : p < 1) {observed trueRichness : ℕ}
    (hobserved : observed ≤ trueRichness) :
    0 < binomialRichnessLikelihood p observed trueRichness := by
  have hchooseNat : 0 < trueRichness.choose observed := Nat.choose_pos hobserved
  have hchoose : (0 : ℝ) < (trueRichness.choose observed : ℝ) := by
    exact_mod_cast hchooseNat
  exact mul_pos
    (mul_pos hchoose (pow_pos hp₀ _))
    (pow_pos (sub_pos.mpr hp₁) _)

lemma binomialRichnessLikelihood_eq_zero_of_lt {p : ℝ}
    {observed trueRichness : ℕ} (hobserved : trueRichness < observed) :
    binomialRichnessLikelihood p observed trueRichness = 0 := by
  simp [binomialRichnessLikelihood, Nat.choose_eq_zero_of_lt hobserved]

@[simp] lemma binomialRichnessLikelihood_same (p : ℝ) (trueRichness : ℕ) :
    binomialRichnessLikelihood p trueRichness trueRichness = p ^ trueRichness := by
  simp [binomialRichnessLikelihood]

@[simp] lemma binomialRichnessLikelihood_zero_observed (p : ℝ) (trueRichness : ℕ) :
    binomialRichnessLikelihood p 0 trueRichness = (1 - p) ^ trueRichness := by
  simp [binomialRichnessLikelihood]

/-- Concrete nonvacuity on the integer support. -/
example : binomialRichnessLikelihood (1 / 2) 1 2 = 1 / 2 := by
  norm_num [binomialRichnessLikelihood, Nat.choose]

end GeoLean.Statistics.TRiPSRichness
