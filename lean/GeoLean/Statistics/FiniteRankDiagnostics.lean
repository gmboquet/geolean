import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic

/-!
# Diagnostics of a finite probability vector

This module contains the algebraic theory of the L1 distance to the uniform
finite law and of normalized Shannon entropy. `Real.negMulLog` supplies the
continuous `0 * log 0 = 0` convention. No probabilistic calibration or
independence assertion is part of this module.
-/

namespace GeoLean.Statistics.FiniteRankDiagnostics

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The common frequency in the uniform law on a finite type. -/
def uniformFrequency : ℝ := 1 / (Fintype.card ι : ℝ)

/-- The uniform finite frequency vector. -/
def uniform : ι → ℝ := fun _ => uniformFrequency (ι := ι)

/-- A point mass at the specified finite index. -/
def pointMass [DecidableEq ι] (i : ι) : ι → ℝ := fun j => if j = i then 1 else 0

/-- L1 discrepancy from the uniform finite frequency vector. -/
def discrepancy (f : ι → ℝ) : ℝ := ∑ i, |f i - uniformFrequency (ι := ι)|

/-- Unnormalized Shannon entropy with the continuous zero-frequency convention. -/
def shannonEntropy (f : ι → ℝ) : ℝ := ∑ i, Real.negMulLog (f i)

/-- Entropy normalized by the logarithm of the finite number of classes. -/
def normalizedEntropy (f : ι → ℝ) : ℝ :=
  shannonEntropy f / Real.log (Fintype.card ι : ℝ)

theorem uniformFrequency_nonneg : 0 ≤ (uniformFrequency (ι := ι)) := by
  unfold uniformFrequency
  positivity

theorem uniformFrequency_pos [Nonempty ι] : 0 < (uniformFrequency (ι := ι)) := by
  unfold uniformFrequency
  positivity

theorem uniform_isProbability [Nonempty ι] : uniform ∈ stdSimplex ℝ ι := by
  refine ⟨fun _ => uniformFrequency_nonneg, ?_⟩
  simp only [uniform, uniformFrequency, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

theorem pointMass_isProbability [DecidableEq ι] (i : ι) :
    pointMass i ∈ stdSimplex ℝ ι := by
  refine ⟨?_, ?_⟩
  · intro j
    by_cases h : j = i <;> simp [pointMass, h]
  · classical
    simp [pointMass]

theorem probability_mem_Icc {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι) (i : ι) :
    f i ∈ Set.Icc (0 : ℝ) 1 :=
  mem_Icc_of_mem_stdSimplex hf i

private theorem sum_uniformFrequency [Nonempty ι] :
    (∑ _ : ι, uniformFrequency (ι := ι)) = 1 :=
  uniform_isProbability.2

theorem discrepancy_nonneg (f : ι → ℝ) : 0 ≤ discrepancy f := by
  unfold discrepancy
  exact Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem discrepancy_uniform [Nonempty ι] : discrepancy (uniform : ι → ℝ) = 0 := by
  simp [discrepancy, uniform]

theorem discrepancy_eq_zero_iff [Nonempty ι] (f : ι → ℝ) :
    discrepancy f = 0 ↔ f = uniform := by
  constructor
  · intro h
    change (∑ i, |f i - uniformFrequency (ι := ι)|) = 0 at h
    have hz : ∀ i ∈ Finset.univ, |f i - uniformFrequency (ι := ι)| = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => abs_nonneg _).mp h
    funext i
    have hi := abs_eq_zero.mp (hz i (Finset.mem_univ i))
    exact sub_eq_zero.mp hi
  · rintro rfl
    exact discrepancy_uniform

theorem discrepancy_le_two [Nonempty ι] {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι) :
    discrepancy f ≤ 2 := by
  have hterm : ∀ i ∈ Finset.univ,
      |f i - uniformFrequency (ι := ι)| ≤ f i + uniformFrequency (ι := ι) := by
    intro i _
    calc
      |f i - uniformFrequency (ι := ι)| ≤ |f i| + |uniformFrequency (ι := ι)| := abs_sub _ _
      _ = f i + uniformFrequency (ι := ι) := by
        rw [abs_of_nonneg (hf.1 i), abs_of_nonneg uniformFrequency_nonneg]
  calc
    discrepancy f ≤ ∑ i, (f i + uniformFrequency (ι := ι)) := Finset.sum_le_sum hterm
    _ = 2 := by rw [Finset.sum_add_distrib, hf.2, sum_uniformFrequency]; norm_num

theorem discrepancy_mem_Icc [Nonempty ι] {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι) :
    discrepancy f ∈ Set.Icc (0 : ℝ) 2 :=
  ⟨discrepancy_nonneg f, discrepancy_le_two hf⟩

private theorem negMulLog_inv_card [Nonempty ι] :
    Real.negMulLog (1 / (Fintype.card ι : ℝ)) =
      Real.log (Fintype.card ι : ℝ) / Fintype.card ι := by
  rw [Real.negMulLog, Real.log_div (by norm_num) (by exact_mod_cast Fintype.card_ne_zero),
    Real.log_one]
  ring

private theorem weighted_average [Nonempty ι] {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι) :
    (∑ i, (1 / (Fintype.card ι : ℝ)) • f i) = 1 / (Fintype.card ι : ℝ) := by
  rw [← Finset.smul_sum, hf.2, smul_eq_mul, mul_one]

private theorem weighted_entropy (f : ι → ℝ) :
    (∑ i, (1 / (Fintype.card ι : ℝ)) • Real.negMulLog (f i)) =
      shannonEntropy f / Fintype.card ι := by
  rw [shannonEntropy, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  simp [smul_eq_mul, div_eq_mul_inv, mul_comm]

private theorem uniform_weight_pos [Nonempty ι] (i : ι) (_hi : i ∈ Finset.univ) :
    0 < (1 / (Fintype.card ι : ℝ)) := by
  positivity

private theorem uniform_weight_sum [Nonempty ι] :
    (∑ _ : ι, (1 / (Fintype.card ι : ℝ))) = 1 := by
  simpa only [one_div, uniformFrequency] using (sum_uniformFrequency (ι := ι))

private theorem probability_mem_nonneg {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι)
    (i : ι) (_hi : i ∈ Finset.univ) : f i ∈ Set.Ici (0 : ℝ) :=
  hf.1 i

theorem shannonEntropy_nonneg {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι) :
    0 ≤ shannonEntropy f := by
  unfold shannonEntropy
  exact Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hf.1 i)
    (probability_mem_Icc hf i).2

theorem shannonEntropy_pointMass [DecidableEq ι] (i : ι) :
    shannonEntropy (pointMass i : ι → ℝ) = 0 := by
  classical
  simp [shannonEntropy, pointMass, Real.negMulLog]

theorem shannonEntropy_uniform [Nonempty ι] :
    shannonEntropy (uniform : ι → ℝ) = Real.log (Fintype.card ι : ℝ) := by
  simp only [shannonEntropy, uniform, uniformFrequency, negMulLog_inv_card,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem shannonEntropy_le_log_of_nonempty [Nonempty ι]
    {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι) :
    shannonEntropy f ≤ Real.log (Fintype.card ι : ℝ) := by
  have hj := Real.concaveOn_negMulLog.le_map_sum
    (t := Finset.univ) (w := fun _ : ι => 1 / (Fintype.card ι : ℝ)) (p := f)
    (fun i hi => (uniform_weight_pos i hi).le) (uniform_weight_sum (ι := ι))
    (probability_mem_nonneg hf)
  rw [weighted_average hf, weighted_entropy, negMulLog_inv_card] at hj
  have hn : 0 < (Fintype.card ι : ℝ) := by positivity
  exact (div_le_div_iff_of_pos_right hn).mp hj

theorem shannonEntropy_le_log [Nonempty ι] {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι) :
    shannonEntropy f ≤ Real.log (Fintype.card ι : ℝ) :=
  shannonEntropy_le_log_of_nonempty hf

private theorem negMulLog_eq_zero_of_nonneg {x : ℝ} (hx : 0 ≤ x)
    (h : Real.negMulLog x = 0) : x = 0 ∨ x = 1 := by
  rw [Real.negMulLog] at h
  rcases mul_eq_zero.mp h with hx0 | hlog
  · exact Or.inl (neg_eq_zero.mp hx0)
  · rcases Real.log_eq_zero.mp hlog with hx0 | hx1 | hxneg
    · exact Or.inl hx0
    · exact Or.inr hx1
    · linarith

theorem shannonEntropy_eq_zero_iff [DecidableEq ι] {f : ι → ℝ}
    (hf : f ∈ stdSimplex ℝ ι) : shannonEntropy f = 0 ↔ ∃ i, f = pointMass i := by
  constructor
  · intro h
    have hterm : ∀ i ∈ Finset.univ, Real.negMulLog (f i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Real.negMulLog_nonneg (hf.1 i)
        (probability_mem_Icc hf i).2).mp h
    have hbinary : ∀ i, f i = 0 ∨ f i = 1 := fun i =>
      negMulLog_eq_zero_of_nonneg (hf.1 i) (hterm i (Finset.mem_univ i))
    obtain ⟨i, hi, hfi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (s := Finset.univ) (f := f) (by rw [hf.2]; norm_num)
    have hfi1 : f i = 1 := (hbinary i).resolve_left hfi
    refine ⟨i, funext fun j => ?_⟩
    by_cases hji : j = i
    · subst j
      simp [pointMass, hfi1]
    · have hsum : (∑ x ∈ Finset.univ.erase i, f x) = 0 := by
        have hsplit := Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)
        rw [hfi1, hf.2] at hsplit
        linarith
      have hj0 : f j = 0 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => hf.1 k)).mp hsum j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      simp [pointMass, hji, hj0]
  · rintro ⟨i, rfl⟩
    exact shannonEntropy_pointMass i

theorem shannonEntropy_eq_log_iff_uniform [Nonempty ι] {f : ι → ℝ}
    (hf : f ∈ stdSimplex ℝ ι) :
    shannonEntropy f = Real.log (Fintype.card ι : ℝ) ↔ f = uniform := by
  have hj := Real.strictConcaveOn_negMulLog.map_sum_eq_iff
    (t := Finset.univ) (w := fun _ : ι => 1 / (Fintype.card ι : ℝ)) (p := f)
    (uniform_weight_pos (ι := ι)) (uniform_weight_sum (ι := ι))
    (probability_mem_nonneg hf)
  rw [weighted_average hf, weighted_entropy, negMulLog_inv_card] at hj
  constructor
  · intro h
    have heq : Real.log (Fintype.card ι : ℝ) / Fintype.card ι =
        shannonEntropy f / Fintype.card ι := by rw [h]
    have heq' := hj.mp heq
    funext i
    have hi := heq' i (Finset.mem_univ i)
    simpa [uniform, uniformFrequency] using hi
  · rintro rfl
    exact shannonEntropy_uniform

theorem log_card_pos [Nonempty ι] (hcard : 1 < Fintype.card ι) :
    0 < Real.log (Fintype.card ι : ℝ) := by
  apply Real.log_pos
  exact_mod_cast hcard

theorem normalizedEntropy_nonneg [Nonempty ι] {f : ι → ℝ}
    (hf : f ∈ stdSimplex ℝ ι) (hcard : 1 < Fintype.card ι) :
    0 ≤ normalizedEntropy f := by
  exact div_nonneg (shannonEntropy_nonneg hf) (log_card_pos hcard).le

theorem normalizedEntropy_le_one [Nonempty ι] {f : ι → ℝ}
    (hf : f ∈ stdSimplex ℝ ι) (hcard : 1 < Fintype.card ι) :
    normalizedEntropy f ≤ 1 := by
  exact (div_le_one (log_card_pos hcard)).mpr (shannonEntropy_le_log hf)

theorem normalizedEntropy_mem_Icc [Nonempty ι] {f : ι → ℝ}
    (hf : f ∈ stdSimplex ℝ ι) (hcard : 1 < Fintype.card ι) :
    normalizedEntropy f ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨normalizedEntropy_nonneg hf hcard, normalizedEntropy_le_one hf hcard⟩

theorem normalizedEntropy_pointMass [Nonempty ι] [DecidableEq ι]
    (hcard : 1 < Fintype.card ι) (i : ι) :
    normalizedEntropy (pointMass i : ι → ℝ) = 0 := by
  have _hlog := log_card_pos (ι := ι) hcard
  rw [normalizedEntropy, shannonEntropy_pointMass, zero_div]

theorem normalizedEntropy_uniform [Nonempty ι] (hcard : 1 < Fintype.card ι) :
    normalizedEntropy (uniform : ι → ℝ) = 1 := by
  rw [normalizedEntropy, shannonEntropy_uniform]
  exact div_self (log_card_pos hcard).ne'

theorem normalizedEntropy_eq_zero_iff [Nonempty ι] [DecidableEq ι]
    {f : ι → ℝ} (hf : f ∈ stdSimplex ℝ ι) (hcard : 1 < Fintype.card ι) :
    normalizedEntropy f = 0 ↔ ∃ i, f = pointMass i := by
  rw [normalizedEntropy, div_eq_zero_iff]
  simp only [log_card_pos hcard |>.ne', or_false]
  exact shannonEntropy_eq_zero_iff hf

theorem normalizedEntropy_eq_one_iff_uniform [Nonempty ι] {f : ι → ℝ}
    (hf : f ∈ stdSimplex ℝ ι) (hcard : 1 < Fintype.card ι) :
    normalizedEntropy f = 1 ↔ f = uniform := by
  rw [normalizedEntropy, div_eq_one_iff_eq (log_card_pos hcard).ne']
  exact shannonEntropy_eq_log_iff_uniform hf

theorem normalizedEntropy_eq_neg_sum_mul_log_div (f : ι → ℝ) :
    normalizedEntropy f =
      -(∑ i, f i * Real.log (f i)) / Real.log (Fintype.card ι : ℝ) := by
  simp only [normalizedEntropy, shannonEntropy, Real.negMulLog, neg_mul,
    Finset.sum_neg_distrib]

end

end GeoLean.Statistics.FiniteRankDiagnostics
