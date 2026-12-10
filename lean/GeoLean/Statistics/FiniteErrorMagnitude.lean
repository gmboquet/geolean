import GeoLean.Statistics.FiniteRMSE
import GeoLean.Statistics.FiniteVariability

/-!
# Mean and root-mean-square magnitude of a finite error record

The squared RMS is the squared mean magnitude plus the population
variance of the magnitudes. The sample size determines a sharp envelope
at a fixed mean magnitude. Uniform replication preserves both means.
-/

namespace GeoLean.Statistics.FiniteErrorMagnitude

open ForecastEfficiency (mean variance)
open FiniteRMSE (rms mean_square_nonneg)
open scoped BigOperators

variable {Index : Type*} [Fintype Index]

noncomputable section

def meanMagnitude (err : Index → ℝ) : ℝ := mean (fun i => |err i|)

theorem meanMagnitude_nonneg (err : Index → ℝ) : 0 ≤ meanMagnitude err :=
  Finset.expect_nonneg fun _ _ => abs_nonneg _

theorem abs_mean_le_meanMagnitude (err : Index → ℝ) : |mean err| ≤ meanMagnitude err := by
  rw [meanMagnitude, mean, mean, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
    abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card Index : ℝ) by positivity)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)

theorem rms_sq_eq_meanMagnitude_sq_add_variance [Nonempty Index] (err : Index → ℝ) :
    rms err ^ 2 = meanMagnitude err ^ 2 + variance (fun i => |err i|) := by
  have h := FiniteRMSE.mean_square_sub (fun i => |err i|) (fun _ => meanMagnitude err)
  have hm : (𝔼 i, |err i| * meanMagnitude err) = meanMagnitude err * meanMagnitude err := by
    simp_rw [mul_comm (|err _|) (meanMagnitude err)]
    rw [← Finset.mul_expect]
    rfl
  simp only [sq_abs, Fintype.expect_const, hm] at h
  change variance (fun i => |err i|) =
    (𝔼 i, (err i) ^ 2) + meanMagnitude err ^ 2 -
      2 * (meanMagnitude err * meanMagnitude err) at h
  rw [rms, Real.sq_sqrt (mean_square_nonneg err)]
  nlinarith only [h]

theorem meanMagnitude_le_rms [Nonempty Index] (err : Index → ℝ) : meanMagnitude err ≤ rms err := by
  have hv := FiniteVariability.variance_nonnegative (fun i => |err i|)
  have h := rms_sq_eq_meanMagnitude_sq_add_variance err
  have hr : 0 ≤ rms err := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (rms err - meanMagnitude err)]

theorem rms_eq_meanMagnitude_iff [Nonempty Index] (err : Index → ℝ) :
    rms err = meanMagnitude err ↔ ∀ i, |err i| = meanMagnitude err := by
  have he := rms_sq_eq_meanMagnitude_sq_add_variance err
  have hv : variance (fun i => |err i|) = 0 ↔ ∀ i, |err i| = meanMagnitude err := by
    unfold variance
    rw [Fintype.expect_eq_sum_div_card,
      div_eq_zero_iff, or_iff_left (show (Fintype.card Index : ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero),
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp [meanMagnitude, sub_eq_zero]
  constructor
  · intro h
    apply hv.mp
    rw [h] at he
    linarith only [he]
  · intro h
    rw [hv.mpr h, add_zero] at he
    have hr : 0 ≤ rms err := Real.sqrt_nonneg _
    exact (sq_eq_sq₀ hr (meanMagnitude_nonneg err)).mp he

private theorem square_sum_ge_sum_squares (values : Index → ℝ) (hn : ∀ i, 0 ≤ values i) :
    (∑ i, values i ^ 2) ≤ (∑ i, values i) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)) (hn i)

private theorem square_sum_eq_sum_squares_iff (values : Index → ℝ) (hn : ∀ i, 0 ≤ values i) :
    (∑ i, values i ^ 2) = (∑ i, values i) ^ 2 ↔ (Function.support values).Subsingleton := by
  classical
  constructor
  · intro he i hi j hj
    by_contra hij
    have hpos : 0 < values i := (hn i).lt_of_ne (Function.mem_support.mp hi).symm
    have hpos' : 0 < values j := (hn j).lt_of_ne (Function.mem_support.mp hj).symm
    have hlt : values i < ∑ k, values k := by
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
      have hle := Finset.single_le_sum (s := Finset.univ.erase i) (f := values)
        (fun k _ => hn k) (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ _⟩)
      linarith
    rw [pow_two, Finset.sum_mul] at he
    have hle (k : Index) (_ : k ∈ Finset.univ) : values k ^ 2 ≤ values k * ∑ l, values l := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun l _ => hn l) (Finset.mem_univ k)) (hn k)
    have hstrong : values i ^ 2 < values i * ∑ l, values l := by
      rw [pow_two]
      exact mul_lt_mul_of_pos_left hlt hpos
    exact (Finset.sum_lt_sum hle ⟨i, Finset.mem_univ i, hstrong⟩).ne he
  · intro h
    by_cases hex : (Function.support values).Nonempty
    · obtain ⟨i, hi⟩ := hex
      have hzero (j : Index) (hj : j ≠ i) : values j = 0 := by
        by_contra hne
        exact hj (h hne hi)
      have hsum : (∑ j, values j) = values i := Finset.sum_eq_single i
        (fun j _ => hzero j) (by simp)
      have hsq : (∑ j, values j ^ 2) = values i ^ 2 := Finset.sum_eq_single i
        (fun j _ hj => by rw [hzero j hj]; norm_num) (by simp)
      rw [hsum, hsq]
    · have hz (j : Index) : values j = 0 := by
        by_contra hne
        exact hex ⟨j, hne⟩
      simp [hz]

private theorem card_mul_meanMagnitude_sq (err : Index → ℝ) [Nonempty Index] :
    (Fintype.card Index : ℝ) * meanMagnitude err ^ 2 =
      (∑ i, |err i|) ^ 2 / (Fintype.card Index : ℝ) := by
  have hc : (Fintype.card Index : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [meanMagnitude, mean, Fintype.expect_eq_sum_div_card]
  field_simp

theorem rms_le_card_sqrt_mul_meanMagnitude [Nonempty Index] (err : Index → ℝ) :
    rms err ≤ Real.sqrt (Fintype.card Index : ℝ) * meanMagnitude err := by
  have hc : 0 < (Fintype.card Index : ℝ) := by exact_mod_cast Fintype.card_pos
  have hright := mul_nonneg (Real.sqrt_nonneg (Fintype.card Index : ℝ)) (meanMagnitude_nonneg err)
  rw [rms, Real.sqrt_le_left hright, mul_pow, Real.sq_sqrt hc.le, card_mul_meanMagnitude_sq,
    Fintype.expect_eq_sum_div_card, div_le_div_iff_of_pos_right hc]
  simpa only [sq_abs] using square_sum_ge_sum_squares (fun i => |err i|) (fun i => abs_nonneg (err i))

theorem rms_eq_card_sqrt_mul_meanMagnitude_iff [Nonempty Index] (err : Index → ℝ) :
    rms err = Real.sqrt (Fintype.card Index : ℝ) * meanMagnitude err ↔
      (Function.support err).Subsingleton := by
  have hc : 0 < (Fintype.card Index : ℝ) := by exact_mod_cast Fintype.card_pos
  have hr : 0 ≤ rms err := Real.sqrt_nonneg _
  have hright := mul_nonneg (Real.sqrt_nonneg (Fintype.card Index : ℝ)) (meanMagnitude_nonneg err)
  rw [← sq_eq_sq₀ hr hright, rms, Real.sq_sqrt (mean_square_nonneg err), mul_pow, Real.sq_sqrt hc.le,
    card_mul_meanMagnitude_sq, Fintype.expect_eq_sum_div_card, div_left_inj' hc.ne']
  simpa only [sq_abs, Function.support, abs_ne_zero] using
    square_sum_eq_sum_squares_iff (fun i => |err i|) (fun i => abs_nonneg (err i))

/-- Replicating every observation with the same multiplicity preserves
both normalized losses even though the number of rows changes. -/
theorem replicate_scores {Copy : Type*} [Fintype Copy] [Nonempty Copy] (err : Index → ℝ) :
    meanMagnitude (fun x : Copy × Index => err x.2) = meanMagnitude err ∧
      rms (fun x : Copy × Index => err x.2) = rms err := by
  constructor
  · simp only [meanMagnitude, mean, ← Finset.univ_product_univ, Finset.expect_product,
      Fintype.expect_const]
  · simp only [rms, ← Finset.univ_product_univ, Finset.expect_product, Fintype.expect_const]

/-- The normalized weighted mean used for a finite area or duration measure. -/
def weightedAverage (weight value : Index → ℝ) : ℝ := (∑ i, weight i * value i) / (∑ i, weight i)

theorem weightedAverage_rescale (weight value : Index → ℝ) {c : ℝ} (hc : c ≠ 0) :
    weightedAverage (fun i => c * weight i) value = weightedAverage weight value := by
  unfold weightedAverage
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_div_mul_left _ _ hc]

theorem weighted_second_moment (weight value : Index → ℝ) (hw : (∑ i, weight i) ≠ 0) :
    weightedAverage weight (fun i => (value i) ^ 2) =
      (weightedAverage weight value) ^ 2 +
        weightedAverage weight (fun i => (value i - weightedAverage weight value) ^ 2) := by
  let m := weightedAverage weight value
  have hsum : (∑ i, weight i * (value i - m) ^ 2) =
      (∑ i, weight i * value i ^ 2) - 2 * m * (∑ i, weight i * value i) +
        m ^ 2 * (∑ i, weight i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change weightedAverage weight (fun i => (value i) ^ 2) = m ^ 2 +
    weightedAverage weight (fun i => (value i - m) ^ 2)
  rw [weightedAverage, weightedAverage, hsum]
  dsimp only [m, weightedAverage]
  field_simp
  ring

/-- For strictly positive weights the sharp cardinality factor is replaced
by the square root of total weight divided by minimum weight. Any positive
lower bound on the weights gives a valid envelope. -/
theorem weighted_rms_le_sqrt_weight_ratio [Nonempty Index] (weight err : Index → ℝ) (m : ℝ)
    (hm : 0 < m) (hw : ∀ i, m ≤ weight i) :
    Real.sqrt (weightedAverage weight (fun i => (err i) ^ 2)) ≤
      Real.sqrt ((∑ i, weight i) / m) * weightedAverage weight (fun i => |err i|) := by
  have hw₀ (i : Index) : 0 < weight i := hm.trans_le (hw i)
  have htotal : 0 < ∑ i, weight i := Finset.sum_pos (fun i _ => hw₀ i) Finset.univ_nonempty
  let a := fun i => weight i * |err i|
  have ha (i : Index) : 0 ≤ a i := mul_nonneg (hw₀ i).le (abs_nonneg _)
  have hsum : m * (∑ i, weight i * (err i) ^ 2) ≤ (∑ i, a i) ^ 2 := by
    apply le_trans _ (square_sum_ge_sum_squares a ha)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    change m * (weight i * (err i) ^ 2) ≤ (weight i * |err i|) ^ 2
    rw [mul_pow, sq_abs, ← mul_assoc, pow_two (weight i)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw i) (hw₀ i).le) (sq_nonneg _)
  have hnonneg : 0 ≤ weightedAverage weight (fun i => |err i|) :=
    div_nonneg (Finset.sum_nonneg fun i _ => ha i) htotal.le
  rw [Real.sqrt_le_left (mul_nonneg (Real.sqrt_nonneg _) hnonneg), mul_pow,
    Real.sq_sqrt (div_nonneg htotal.le hm.le), weightedAverage, weightedAverage]
  change (∑ i, weight i * (err i) ^ 2) / (∑ i, weight i) ≤
    ((∑ i, weight i) / m) * ((∑ i, a i) / (∑ i, weight i)) ^ 2
  have hleft : (∑ i, weight i * (err i) ^ 2) / (∑ i, weight i) =
      (m * (∑ i, weight i * (err i) ^ 2)) / (m * (∑ i, weight i)) :=
    (mul_div_mul_left _ _ hm.ne').symm
  have hright : ((∑ i, weight i) / m) * ((∑ i, a i) / (∑ i, weight i)) ^ 2 =
      (∑ i, a i) ^ 2 / (m * (∑ i, weight i)) := by
    field_simp
  rw [hleft, hright]
  exact div_le_div_of_nonneg_right hsum (mul_nonneg hm.le htotal.le)

end

end GeoLean.Statistics.FiniteErrorMagnitude
