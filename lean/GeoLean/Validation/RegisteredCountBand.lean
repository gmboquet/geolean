import GeoLean.Validation.AssemblageBinomialTail
import Mathlib.Topology.Instances.Real.Lemmas

/-! The registered count maps undetectable positive counts to zero. The
mass of an interval can be nonmonotone in detection probability, even though
both cumulative probabilities are monotone. -/
namespace GeoLean.Validation.RegisteredCountBand

open AssemblageObservation
open scoped BigOperators

def detectedCount (limit count : ℕ) : ℕ := if count < limit then 0 else count

theorem detectedCount_below (limit count cutoff : ℕ) (positive : 0 < cutoff) :
    detectedCount limit count < cutoff ↔ count < max limit cutoff := by
  by_cases censored : count < limit
  · simpa only [detectedCount, if_pos censored, positive, true_iff] using
      (censored.trans_le (le_max_left limit cutoff))
  · rw [detectedCount, if_neg censored]
    simp [censored]

def below (trials limit cutoff success failure : ℕ) : ℚ :=
  if cutoff = 0 then 0 else 1 - upperTail trials (max limit cutoff) success failure

def normalizedDetection (success failure : ℕ) : ℚ := (success : ℚ) / (success + failure : ℕ)

private theorem tail_in_unit (trials cutoff success failure : ℕ) (positive : 0 < success + failure) :
    0 ≤ upperTail trials cutoff success failure ∧ upperTail trials cutoff success failure ≤ 1 := by
  constructor
  · simp only [upperTail, Rat.divInt_eq_div, Int.cast_natCast]
    positivity
  · rw [← upperTail_zeroCutoff trials success failure positive]
    exact upperTail_antitone_cutoff trials success failure (Nat.zero_le cutoff)

theorem below_in_unit (trials limit cutoff success failure : ℕ) (positive : 0 < success + failure) :
    below trials limit cutoff success failure ∈ Set.Icc (0 : ℚ) 1 := by
  by_cases zero : cutoff = 0
  · simp [below, zero]
  · have bound := tail_in_unit trials (max limit cutoff) success failure positive
    simp only [below, if_neg zero, Set.mem_Icc]
    exact ⟨by linarith [bound.2], by linarith [bound.1]⟩

theorem below_monotone_cutoff (trials limit success failure : ℕ) (positive : 0 < success + failure) :
    Monotone (fun cutoff => below trials limit cutoff success failure) := by
  intro lo hi ordered
  change below trials limit lo success failure ≤ below trials limit hi success failure
  by_cases zero : lo = 0
  · rw [show below trials limit lo success failure = 0 by simp [below, zero]]
    exact (below_in_unit trials limit hi success failure positive).1
  · have hiNonzero : hi ≠ 0 := by omega
    simp only [below, if_neg zero, if_neg hiNonzero]
    exact sub_le_sub_left (upperTail_antitone_cutoff trials success failure (max_le_max_left limit ordered)) 1

theorem below_antitone_detection (trials limit cutoff : ℕ) {ls lf hs hf : ℕ}
    (low : 0 < ls + lf) (high : 0 < hs + hf) (ordered : normalizedDetection ls lf ≤ normalizedDetection hs hf) :
    below trials limit cutoff hs hf ≤ below trials limit cutoff ls lf := by
  by_cases zero : cutoff = 0
  · simp [below, zero]
  · simp only [below, if_neg zero]
    exact sub_le_sub_left (upperTail_monotone_probability trials (max limit cutoff) low high ordered) 1

def belowNumerator (trials limit cutoff success failure : ℕ) : ℕ :=
  ∑ count ∈ (Finset.range (trials + 1)).filter (fun count => detectedCount limit count < cutoff),
    success ^ count * failure ^ (trials - count) * trials.choose count

/-- Exact normalized count mass, using the same binomial coefficients and
censoring as the retained finite count forecast. -/
theorem below_eq_normalized_sum (trials limit cutoff success failure : ℕ)
    (positive : 0 < success + failure) :
    below trials limit cutoff success failure =
      (belowNumerator trials limit cutoff success failure : ℚ) / ((success + failure) ^ trials : ℕ) := by
  by_cases zero : cutoff = 0
  · simp [below, belowNumerator, zero]
  · let k := max limit cutoff
    have sameFilter : (Finset.range (trials + 1)).filter (fun j => detectedCount limit j < cutoff) =
        (Finset.range (trials + 1)).filter (fun j => ¬ k ≤ j) := by
      ext j
      simp only [Finset.mem_filter, detectedCount_below limit j cutoff (Nat.pos_of_ne_zero zero), not_le, k]
    have split : upperTailNumerator trials k success failure + belowNumerator trials limit cutoff success failure =
        (success + failure) ^ trials := by
      rw [belowNumerator, sameFilter, ← upperTailNumerator_zeroCutoff trials success failure]
      unfold upperTailNumerator
      let mass (j : ℕ) := success ^ j * failure ^ (trials - j) * trials.choose j
      change (∑ j ∈ (Finset.range (trials + 1)).filter (fun j => k ≤ j), mass j) +
        (∑ j ∈ (Finset.range (trials + 1)).filter (fun j => ¬ k ≤ j), mass j) =
          ∑ j ∈ (Finset.range (trials + 1)).filter (fun j => 0 ≤ j), mass j
      rw [Finset.sum_filter_add_sum_filter_not]
      simp
    have denominator : (((success + failure) ^ trials : ℕ) : ℚ) ≠ 0 := by
      exact_mod_cast pow_ne_zero trials positive.ne'
    have splitQ : ((upperTailNumerator trials k success failure : ℕ) : ℚ) +
        ((belowNumerator trials limit cutoff success failure : ℕ) : ℚ) =
        (((success + failure) ^ trials : ℕ) : ℚ) := by exact_mod_cast split
    simp only [below, if_neg zero, upperTail, Rat.divInt_eq_div, Int.cast_natCast]
    change 1 - (upperTailNumerator trials k success failure : ℚ) / (((success + failure) ^ trials : ℕ) : ℚ) = _
    field_simp [denominator]
    linarith only [splitQ]

def bandMass (trials limit lower upper success failure : ℕ) : ℚ :=
  below trials limit upper.succ success failure - below trials limit lower success failure

def bandBounds (trials limit lower upper ls lf hs hf : ℕ) : ℚ × ℚ :=
  (max 0 (below trials limit upper.succ hs hf - below trials limit lower ls lf),
   min 1 (below trials limit upper.succ ls lf - below trials limit lower hs hf))

/-- The band likelihood is enclosed for every rational effective detection
probability within the selected endpoints. No joint-sampling law is used. -/
theorem bandMass_enclosed (trials limit lower upper : ℕ) {ls lf s f hs hf : ℕ}
    (orderedCount : lower ≤ upper) (lp : 0 < ls + lf) (cp : 0 < s + f) (hp : 0 < hs + hf)
    (above : normalizedDetection ls lf ≤ normalizedDetection s f)
    (belowHigh : normalizedDetection s f ≤ normalizedDetection hs hf) :
    bandMass trials limit lower upper s f ∈
      Set.Icc (bandBounds trials limit lower upper ls lf hs hf).1
        (bandBounds trials limit lower upper ls lf hs hf).2 := by
  have leftBegin := below_antitone_detection trials limit lower lp cp above
  have leftEnd := below_antitone_detection trials limit upper.succ lp cp above
  have rightBegin := below_antitone_detection trials limit lower cp hp belowHigh
  have rightEnd := below_antitone_detection trials limit upper.succ cp hp belowHigh
  have nonnegative : 0 ≤ bandMass trials limit lower upper s f :=
    sub_nonneg.mpr (below_monotone_cutoff trials limit s f cp (orderedCount.trans (Nat.le_succ upper)))
  have atMostOne : bandMass trials limit lower upper s f ≤ 1 := by
    unfold bandMass
    linarith [(below_in_unit trials limit upper.succ s f cp).2, (below_in_unit trials limit lower s f cp).1]
  exact ⟨max_le nonnegative (sub_le_sub rightEnd leftBegin),
    le_min atMostOne (sub_le_sub leftEnd rightBegin)⟩

theorem uniform_exclusion (trials limit lower upper : ℕ) {ls lf s f hs hf : ℕ} (threshold : ℚ)
    (orderedCount : lower ≤ upper) (lp : 0 < ls + lf) (cp : 0 < s + f) (hp : 0 < hs + hf)
    (above : normalizedDetection ls lf ≤ normalizedDetection s f)
    (belowHigh : normalizedDetection s f ≤ normalizedDetection hs hf)
    (fails : (bandBounds trials limit lower upper ls lf hs hf).2 < threshold) :
    bandMass trials limit lower upper s f < threshold :=
  (bandMass_enclosed trials limit lower upper orderedCount lp cp hp above belowHigh).2.trans_lt fails

private noncomputable def belowPolynomial (trials limit cutoff : ℕ) (p : ℝ) : ℝ :=
  ∑ count ∈ (Finset.range (trials + 1)).filter (fun count => detectedCount limit count < cutoff),
    p ^ count * (1 - p) ^ (trials - count) * (trials.choose count : ℝ)

noncomputable def realBandMass (trials limit lower upper : ℕ) (p : ℝ) : ℝ :=
  belowPolynomial trials limit upper.succ p - belowPolynomial trials limit lower p

private theorem below_cast_eq_polynomial (trials limit cutoff success failure : ℕ)
    (positive : 0 < success + failure) :
    (below trials limit cutoff success failure : ℝ) =
      belowPolynomial trials limit cutoff (normalizedDetection success failure) := by
  rw [below_eq_normalized_sum trials limit cutoff success failure positive]
  simp only [Rat.cast_div, Rat.cast_natCast, belowNumerator, belowPolynomial, normalizedDetection]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro count member
  have within : count ≤ trials := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp member).1)
  have totalPositive : (0 : ℝ) < (success : ℝ) + failure := by exact_mod_cast positive
  have failureShare : 1 - (success : ℝ) / ((success : ℝ) + failure) =
      (failure : ℝ) / ((success : ℝ) + failure) := by field_simp; ring
  rw [failureShare, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le within, div_mul_eq_mul_div]

theorem bandMass_cast_eq_polynomial (trials limit lower upper success failure : ℕ)
    (positive : 0 < success + failure) :
    (bandMass trials limit lower upper success failure : ℝ) =
      realBandMass trials limit lower upper (normalizedDetection success failure) := by
  simp only [realBandMass, bandMass, Rat.cast_sub, below_cast_eq_polynomial _ _ _ _ _ positive]

private theorem continuous_realBandMass (trials limit lower upper : ℕ) :
    Continuous (realBandMass trials limit lower upper) := by
  unfold realBandMass belowPolynomial
  apply Continuous.sub <;> apply continuous_finset_sum
  all_goals
    intro j _
    exact ((continuous_id.pow j).mul ((continuous_const.sub continuous_id).pow (trials - j))).mul continuous_const

private theorem rational_interval_dense (a b : ℚ) {p : ℝ} (lo : (a : ℝ) ≤ p) (hi : p ≤ (b : ℝ)) :
    p ∈ closure (((↑) : ℚ → ℝ) '' Set.Icc a b) := by
  rcases lo.eq_or_lt with equal | strict
  · have ordered : a ≤ b := by exact_mod_cast lo.trans hi
    exact subset_closure ⟨a, ⟨le_rfl, ordered⟩, equal⟩
  · rw [Metric.mem_closure_iff]
    intro ε positive
    obtain ⟨q, left, right⟩ := exists_rat_btwn (max_lt strict (sub_lt_self p positive))
    have qa : (a : ℝ) ≤ q := le_of_lt ((le_max_left _ _).trans_lt left)
    have qb : (q : ℝ) ≤ b := right.le.trans hi
    refine ⟨q, ⟨q, ⟨by exact_mod_cast qa, by exact_mod_cast qb⟩, rfl⟩, ?_⟩
    have near : p - ε < (q : ℝ) := (le_max_right _ _).trans_lt left
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

private theorem rational_detection_weights (q : ℚ) (nonnegative : 0 ≤ q) (atMostOne : q ≤ 1) :
    ∃ s f : ℕ, 0 < s + f ∧ normalizedDetection s f = q := by
  have nonnegativeNum : 0 ≤ q.num := Rat.num_nonneg.mpr nonnegative
  have numeratorCast : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg nonnegativeNum
  have denominatorPositive : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have bound : (q.num : ℚ) ≤ q.den := by
    rw [← Rat.num_div_den q] at atMostOne
    exact (div_le_iff₀ denominatorPositive).mp atMostOne |>.trans_eq (one_mul _)
  have within : q.num.toNat ≤ q.den := by exact_mod_cast (show (q.num.toNat : ℚ) ≤ q.den by
    rw [← Int.cast_natCast, numeratorCast]; exact bound)
  refine ⟨q.num.toNat, q.den - q.num.toNat, ?_, ?_⟩
  · simpa only [Nat.add_sub_of_le within] using q.den_pos
  · unfold normalizedDetection
    rw [Nat.add_sub_of_le within, ← Int.cast_natCast, numeratorCast, Rat.num_div_den]

/-- Extend the exact endpoint enclosure by polynomial continuity to every
real detection probability in the same registered closed interval. -/
theorem realBandMass_enclosed (trials limit lower upper ls lf hs hf : ℕ) (p : ℝ)
    (orderedCount : lower ≤ upper) (lp : 0 < ls + lf) (hp : 0 < hs + hf)
    (above : (normalizedDetection ls lf : ℝ) ≤ p) (belowHigh : p ≤ (normalizedDetection hs hf : ℝ)) :
    realBandMass trials limit lower upper p ∈
      Set.Icc ((bandBounds trials limit lower upper ls lf hs hf).1 : ℝ)
        ((bandBounds trials limit lower upper ls lf hs hf).2 : ℝ) := by
  let accepted := (realBandMass trials limit lower upper) ⁻¹'
    Set.Icc ((bandBounds trials limit lower upper ls lf hs hf).1 : ℝ)
      ((bandBounds trials limit lower upper ls lf hs hf).2 : ℝ)
  have closed : IsClosed accepted := isClosed_Icc.preimage (continuous_realBandMass trials limit lower upper)
  have members : (((↑) : ℚ → ℝ) '' Set.Icc (normalizedDetection ls lf) (normalizedDetection hs hf)) ⊆ accepted := by
    rintro _ ⟨q, ⟨low, high⟩, rfl⟩
    have lowNonnegative : 0 ≤ normalizedDetection ls lf := by unfold normalizedDetection; positivity
    have highAtMostOne : normalizedDetection hs hf ≤ 1 := by
      unfold normalizedDetection
      exact (div_le_one (by exact_mod_cast hp : (0 : ℚ) < (hs + hf : ℕ))).mpr (by exact_mod_cast Nat.le_add_right hs hf)
    obtain ⟨s, f, cp, represents⟩ := rational_detection_weights q (lowNonnegative.trans low) (high.trans highAtMostOne)
    have inside := bandMass_enclosed trials limit lower upper orderedCount lp cp hp
      (show normalizedDetection ls lf ≤ normalizedDetection s f by rwa [represents])
      (show normalizedDetection s f ≤ normalizedDetection hs hf by rwa [represents])
    change realBandMass trials limit lower upper (q : ℝ) ∈
      Set.Icc ((bandBounds trials limit lower upper ls lf hs hf).1 : ℝ)
        ((bandBounds trials limit lower upper ls lf hs hf).2 : ℝ)
    rw [← represents, ← bandMass_cast_eq_polynomial trials limit lower upper s f cp]
    exact ⟨by exact_mod_cast inside.1, by exact_mod_cast inside.2⟩
  exact closure_minimal members closed (rational_interval_dense _ _ above belowHigh)

#print axioms detectedCount_below
#print axioms below_eq_normalized_sum
#print axioms bandMass_enclosed
#print axioms uniform_exclusion
#print axioms bandMass_cast_eq_polynomial
#print axioms realBandMass_enclosed

end GeoLean.Validation.RegisteredCountBand
