import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic

/-! Finite monotone section inference for OneStrata R01.

Age bins increase in Ma. A path from a lower to a higher horizon may stay
at its age or move to a younger bin. The mass at a selected horizon is the
product of its forward weight and the backward weight of later horizons.
-/
namespace GeoLean.OneStrata.R01.MonotonePath

open scoped BigOperators

variable {bins : ℕ}

abbrev Weights (bins : ℕ) := Fin bins → ℝ

noncomputable def atLeast (weight : Weights bins) (bin : Fin bins) : ℝ :=
  ∑ older ∈ Finset.univ.filter (bin ≤ ·), weight older

noncomputable def atMost (weight : Weights bins) (bin : Fin bins) : ℝ :=
  ∑ younger ∈ Finset.univ.filter (· ≤ bin), weight younger

/-- Extend the weighted prefix by one horizon. -/
noncomputable def forwardStep (previous horizon : Weights bins) : Weights bins :=
  fun bin => horizon bin * atLeast previous bin

/-- Extend the tail backward across one horizon. The current bin's own
likelihood is already in its forward weight. -/
noncomputable def backwardStep (horizon tail : Weights bins) : Weights bins :=
  fun bin => atMost (fun next => horizon next * tail next) bin

theorem cut_move (previous horizon tail : Weights bins) :
    (∑ bin, forwardStep previous horizon bin * tail bin) =
      ∑ bin, previous bin * backwardStep horizon tail bin := by
  unfold forwardStep backwardStep atLeast atMost
  simp only [Finset.sum_filter, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro older _
  apply Finset.sum_congr rfl
  intro younger _
  by_cases ordered : younger ≤ older
  · simp [ordered, mul_assoc, mul_left_comm]
  · simp [ordered]

noncomputable def backwardTail : List (Weights bins) → Weights bins
  | [] => fun _ => 1
  | horizon :: tail => backwardStep horizon (backwardTail tail)

noncomputable def totalPathWeight (forwardMass : Weights bins)
    (remaining : List (Weights bins)) : ℝ :=
  ∑ bin, (remaining.foldl forwardStep forwardMass) bin

/-- The forward total equals the sum of masses from any prefix and its
matching suffix. In both calculations the head of `remaining` is the
first higher horizon. -/
theorem total_eq_cut (forwardMass : Weights bins) (remaining : List (Weights bins)) :
    totalPathWeight forwardMass remaining = ∑ bin, forwardMass bin * backwardTail remaining bin := by
  induction remaining generalizing forwardMass with
  | nil => simp [totalPathWeight, backwardTail]
  | cons horizon tail ih =>
      change totalPathWeight (forwardStep forwardMass horizon) tail = _
      rw [ih]
      exact cut_move forwardMass horizon (backwardTail tail)

/-- Each later horizon must admit a positively weighted bin no older than
the bin at the previous horizon. -/
def SupportsPath (previous : Fin bins) : List (Weights bins) → Prop
  | [] => True
  | horizon :: remaining =>
    ∃ next, next ≤ previous ∧ 0 < horizon next ∧ SupportsPath next remaining

private theorem backwardTail_nonneg (remaining : List (Weights bins))
    (nonnegative : ∀ horizon ∈ remaining, ∀ bin, 0 ≤ horizon bin) (previous : Fin bins) :
    0 ≤ backwardTail remaining previous := by
  induction remaining generalizing previous with
  | nil => simp [backwardTail]
  | cons horizon rest ih =>
      have rest_nonnegative : ∀ weights ∈ rest, ∀ bin, 0 ≤ weights bin :=
        fun weights member => nonnegative weights (List.mem_cons_of_mem _ member)
      simpa only [backwardTail, backwardStep, atMost] using
        (Finset.sum_nonneg fun next _ => mul_nonneg
          (nonnegative horizon (List.mem_cons_self ..) next) (ih rest_nonnegative next) :
          0 ≤ ∑ next ∈ Finset.univ.filter (· ≤ previous), horizon next * backwardTail rest next)

private theorem positive_product_iff {a b : ℝ} (ha : 0 ≤ a) :
    0 < a * b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro positive
    rcases mul_pos_iff.mp positive with both_positive | ⟨negative, _⟩
    · exact both_positive
    · exact ((not_lt_of_ge ha) negative).elim
  · exact fun ⟨left, right⟩ => mul_pos left right

theorem backwardTail_pos_iff (remaining : List (Weights bins))
    (nonnegative : ∀ horizon ∈ remaining, ∀ bin, 0 ≤ horizon bin) (previous : Fin bins) :
    0 < backwardTail remaining previous ↔ SupportsPath previous remaining := by
  induction remaining generalizing previous with
  | nil => simp [backwardTail, SupportsPath]
  | cons horizon rest ih =>
      have rest_nonnegative : ∀ weights ∈ rest, ∀ bin, 0 ≤ weights bin :=
        fun weights member => nonnegative weights (List.mem_cons_of_mem _ member)
      have product_nonnegative (bin : Fin bins) : 0 ≤ horizon bin * backwardTail rest bin :=
        mul_nonneg (nonnegative horizon (List.mem_cons_self ..) bin)
          (backwardTail_nonneg rest rest_nonnegative bin)
      simp only [backwardTail, backwardStep, atMost, SupportsPath]
      rw [Finset.sum_pos_iff_of_nonneg (fun bin _ => product_nonnegative bin)]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨next, order, positive⟩
        obtain ⟨at_horizon, at_tail⟩ :=
          (positive_product_iff (nonnegative horizon (List.mem_cons_self ..) next)).mp positive
        exact ⟨next, order, at_horizon, (ih rest_nonnegative next).mp at_tail⟩
      · rintro ⟨next, order, at_horizon, at_tail⟩
        exact ⟨next, order, mul_pos at_horizon ((ih rest_nonnegative next).mpr at_tail)⟩

/-- Positive path mass is equivalent to a monotone path with positive weight
at every horizon. -/
theorem totalPathWeight_pos_iff (first : Weights bins) (remaining : List (Weights bins))
    (first_nonnegative : ∀ bin, 0 ≤ first bin)
    (later_nonnegative : ∀ horizon ∈ remaining, ∀ bin, 0 ≤ horizon bin) :
    0 < totalPathWeight first remaining ↔ ∃ bin, 0 < first bin ∧ SupportsPath bin remaining := by
  rw [total_eq_cut, Finset.sum_pos_iff_of_nonneg (fun bin _ =>
    mul_nonneg (first_nonnegative bin) (backwardTail_nonneg remaining later_nonnegative bin))]
  simp only [Finset.mem_univ, true_and]
  apply exists_congr
  intro bin
  rw [positive_product_iff (first_nonnegative bin),
    backwardTail_pos_iff remaining later_nonnegative bin]

/-- An empty or contradictory monotone support has zero mass and cannot
be interpreted as a posterior probability distribution. -/
theorem totalPathWeight_eq_zero_iff (first : Weights bins) (remaining : List (Weights bins))
    (first_nonnegative : ∀ bin, 0 ≤ first bin)
    (later_nonnegative : ∀ horizon ∈ remaining, ∀ bin, 0 ≤ horizon bin) :
    totalPathWeight first remaining = 0 ↔ ¬ ∃ bin, 0 < first bin ∧ SupportsPath bin remaining := by
  rw [← totalPathWeight_pos_iff first remaining first_nonnegative later_nonnegative]
  have nonnegative : 0 ≤ totalPathWeight first remaining := by
    rw [total_eq_cut]
    exact Finset.sum_nonneg fun bin _ =>
      mul_nonneg (first_nonnegative bin) (backwardTail_nonneg remaining later_nonnegative bin)
  constructor
  · intro zero
    rw [zero]
    exact lt_irrefl 0
  · exact fun not_pos => le_antisymm (le_of_not_gt not_pos) nonnegative

noncomputable def massAt (forwardMass : Weights bins) (remaining : List (Weights bins))
    (selected : Fin bins) : ℝ :=
  totalPathWeight (fun bin => if bin = selected then forwardMass bin else 0) remaining

/-- Conditioning by retaining only the selected bin in the forward vector
gives the same unnormalized weight as the local forward/backward product. -/
theorem massAt_eq_product (forwardMass : Weights bins) (remaining : List (Weights bins))
    (selected : Fin bins) :
    massAt forwardMass remaining selected = forwardMass selected * backwardTail remaining selected := by
  rw [massAt, total_eq_cut]
  simp [ite_mul]

theorem sum_normalized_masses (forwardMass : Weights bins) (remaining : List (Weights bins))
    (positive : 0 < totalPathWeight forwardMass remaining) :
    (∑ bin, massAt forwardMass remaining bin / totalPathWeight forwardMass remaining) = 1 := by
  simp only [massAt_eq_product, div_eq_mul_inv, ← Finset.sum_mul]
  rw [← total_eq_cut, mul_inv_cancel₀ (ne_of_gt positive)]

/-- Normalize an exact weight vector by its total mass. The caller needs
positive mass to interpret the result as a probability distribution. -/
noncomputable def normalizeWeights (weights : Weights bins) : Weights bins :=
  fun bin => weights bin / ∑ other, weights other

private noncomputable def scaleWeights (factor : ℝ) (weights : Weights bins) : Weights bins :=
  fun bin => factor * weights bin

private theorem normalizeWeights_scale (factor : ℝ) (weights : Weights bins)
    (nonzero : factor ≠ 0) :
    normalizeWeights (scaleWeights factor weights) = normalizeWeights weights := by
  funext bin
  simp only [normalizeWeights, scaleWeights, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ nonzero

private theorem normalizeWeights_eq_scale (weights : Weights bins) :
    normalizeWeights weights = scaleWeights (∑ bin, weights bin)⁻¹ weights := by
  funext bin
  simp [normalizeWeights, scaleWeights, div_eq_mul_inv, mul_comm]

/-- Per-horizon and prefix normalization leave the next normalized prefix
unchanged in exact arithmetic when both rescaling masses are nonzero. -/
theorem normalizeForwardStep_eq (previous horizon : Weights bins)
    (previous_mass : (∑ bin, previous bin) ≠ 0) (horizon_mass : (∑ bin, horizon bin) ≠ 0) :
    normalizeWeights (forwardStep (normalizeWeights previous) (normalizeWeights horizon)) =
      normalizeWeights (forwardStep previous horizon) := by
  rw [normalizeWeights_eq_scale previous, normalizeWeights_eq_scale horizon]
  have scaled (a b : ℝ) :
      forwardStep (scaleWeights a previous) (scaleWeights b horizon) =
        scaleWeights (a * b) (forwardStep previous horizon) := by
    funext bin
    simp only [forwardStep, atLeast, scaleWeights, ← Finset.mul_sum]
    ac_rfl
  rw [scaled, normalizeWeights_scale _ _
    (mul_ne_zero (inv_ne_zero previous_mass) (inv_ne_zero horizon_mass))]

/-- Per-horizon and tail normalization leave the next normalized tail
unchanged in exact arithmetic when both rescaling masses are nonzero. -/
theorem normalizeBackwardStep_eq (horizon tail : Weights bins)
    (horizon_mass : (∑ bin, horizon bin) ≠ 0) (tail_mass : (∑ bin, tail bin) ≠ 0) :
    normalizeWeights (backwardStep (normalizeWeights horizon) (normalizeWeights tail)) =
      normalizeWeights (backwardStep horizon tail) := by
  rw [normalizeWeights_eq_scale horizon, normalizeWeights_eq_scale tail]
  have scaled (a b : ℝ) :
      backwardStep (scaleWeights a horizon) (scaleWeights b tail) =
        scaleWeights (a * b) (backwardStep horizon tail) := by
    funext bin
    simp only [backwardStep, atMost, scaleWeights, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro younger _
    ac_rfl
  rw [scaled, normalizeWeights_scale _ _
    (mul_ne_zero (inv_ne_zero horizon_mass) (inv_ne_zero tail_mass))]

/-- Multiplying the separately normalized prefix and tail and normalizing
at the cut recovers the marginal of the original monotone paths. -/
theorem normalizeCut_eq_marginal (forwardMass : Weights bins) (remaining : List (Weights bins))
    (forward_total : (∑ bin, forwardMass bin) ≠ 0)
    (tail_total : (∑ bin, backwardTail remaining bin) ≠ 0) :
    normalizeWeights (fun bin =>
      normalizeWeights forwardMass bin * normalizeWeights (backwardTail remaining) bin) =
      fun bin => massAt forwardMass remaining bin / totalPathWeight forwardMass remaining := by
  rw [normalizeWeights_eq_scale forwardMass, normalizeWeights_eq_scale (backwardTail remaining)]
  have scaled (a b : ℝ) :
      (fun bin => scaleWeights a forwardMass bin * scaleWeights b (backwardTail remaining) bin) =
        scaleWeights (a * b) (fun bin => forwardMass bin * backwardTail remaining bin) := by
    funext bin
    simp only [scaleWeights]
    ac_rfl
  rw [scaled, normalizeWeights_scale _ _
    (mul_ne_zero (inv_ne_zero forward_total) (inv_ne_zero tail_total))]
  funext bin
  rw [massAt_eq_product, total_eq_cut]
  rfl

/-- Replay the forward recurrence with a normalized horizon and prefix at each step. -/
noncomputable def normalizedForwardMass (first : Weights bins)
    (remaining : List (Weights bins)) : Weights bins :=
  remaining.foldl (fun previous horizon =>
    normalizeWeights (forwardStep previous (normalizeWeights horizon))) (normalizeWeights first)

theorem normalizedForwardMass_eq (first : Weights bins) (remaining : List (Weights bins))
    (prefix_mass : ∀ earlier later : List (Weights bins), remaining = earlier ++ later →
      (∑ bin, (earlier.foldl forwardStep first) bin) ≠ 0)
    (horizon_mass : ∀ horizon ∈ remaining, (∑ bin, horizon bin) ≠ 0) :
    normalizedForwardMass first remaining = normalizeWeights (remaining.foldl forwardStep first) := by
  induction remaining generalizing first with
  | nil => rfl
  | cons horizon rest ih =>
      have first_mass : (∑ bin, first bin) ≠ 0 := prefix_mass [] (horizon :: rest) rfl
      change rest.foldl (fun previous next =>
          normalizeWeights (forwardStep previous (normalizeWeights next)))
          (normalizeWeights (forwardStep (normalizeWeights first) (normalizeWeights horizon))) =
        normalizeWeights (rest.foldl forwardStep (forwardStep first horizon))
      rw [normalizeForwardStep_eq first horizon first_mass (horizon_mass horizon (by simp))]
      change normalizedForwardMass (forwardStep first horizon) rest = _
      apply ih
      · intro earlier later split
        exact prefix_mass (horizon :: earlier) later (congrArg (horizon :: ·) split)
      · intro next member
        exact horizon_mass next (by simp [member])

/-- The backward recurrence with normalized horizons and tails. The empty
tail may be normalized because its weight is constant across bins. -/
noncomputable def normalizedBackwardTail : List (Weights bins) → Weights bins
  | [] => normalizeWeights (fun _ => 1)
  | horizon :: rest =>
    normalizeWeights (backwardStep (normalizeWeights horizon) (normalizedBackwardTail rest))

theorem normalizedBackwardTail_eq (remaining : List (Weights bins))
    (suffix_mass : ∀ earlier later : List (Weights bins), remaining = earlier ++ later →
      (∑ bin, backwardTail later bin) ≠ 0)
    (horizon_mass : ∀ horizon ∈ remaining, (∑ bin, horizon bin) ≠ 0) :
    normalizedBackwardTail remaining = normalizeWeights (backwardTail remaining) := by
  induction remaining with
  | nil => rfl
  | cons horizon rest ih =>
      have rest_eq : normalizedBackwardTail rest = normalizeWeights (backwardTail rest) := by
        apply ih
        · intro earlier later split
          exact suffix_mass (horizon :: earlier) later (congrArg (horizon :: ·) split)
        · intro next member
          exact horizon_mass next (by simp [member])
      change normalizeWeights (backwardStep (normalizeWeights horizon) (normalizedBackwardTail rest)) =
        normalizeWeights (backwardStep horizon (backwardTail rest))
      rw [rest_eq, normalizeBackwardStep_eq]
      · exact horizon_mass horizon (by simp)
      · exact suffix_mass [horizon] rest rfl

/-- The full, per-step normalized algorithm computes the original path marginal
at the last horizon of the selected forward prefix. -/
theorem normalizedPathMarginal_eq (first : Weights bins) (toCut afterCut : List (Weights bins))
    (prefix_mass : ∀ earlier later : List (Weights bins), toCut = earlier ++ later →
      (∑ bin, (earlier.foldl forwardStep first) bin) ≠ 0)
    (suffix_mass : ∀ earlier later : List (Weights bins), afterCut = earlier ++ later →
      (∑ bin, backwardTail later bin) ≠ 0)
    (horizon_mass : ∀ horizon ∈ toCut ++ afterCut, (∑ bin, horizon bin) ≠ 0) :
    normalizeWeights (fun bin =>
      normalizedForwardMass first toCut bin * normalizedBackwardTail afterCut bin) =
      fun bin => massAt (toCut.foldl forwardStep first) afterCut bin /
        totalPathWeight (toCut.foldl forwardStep first) afterCut := by
  rw [normalizedForwardMass_eq first toCut prefix_mass (fun horizon member =>
        horizon_mass horizon (List.mem_append_left _ member)),
      normalizedBackwardTail_eq afterCut suffix_mass (fun horizon member =>
        horizon_mass horizon (List.mem_append_right _ member))]
  exact normalizeCut_eq_marginal _ _ (prefix_mass toCut [] (by simp)) (suffix_mass [] afterCut rfl)

/-- Pointwise bounds on nonnegative weights propagate through each exact
forward update, including its ordered suffix sum. -/
theorem forwardStep_le_of_pointwise (previous horizon previousUpper horizonUpper : Weights bins)
    (previous_nonnegative : ∀ bin, 0 ≤ previous bin) (horizon_nonnegative : ∀ bin, 0 ≤ horizon bin)
    (previous_le : ∀ bin, previous bin ≤ previousUpper bin)
    (horizon_le : ∀ bin, horizon bin ≤ horizonUpper bin) (bin : Fin bins) :
    forwardStep previous horizon bin ≤ forwardStep previousUpper horizonUpper bin := by
  unfold forwardStep atLeast
  exact mul_le_mul (horizon_le bin) (Finset.sum_le_sum fun other _ => previous_le other)
    (Finset.sum_nonneg fun other _ => previous_nonnegative other)
    ((horizon_nonnegative bin).trans (horizon_le bin))

/-- Pointwise bounds on nonnegative weights propagate through each exact
backward update, including its ordered prefix sum. -/
theorem backwardStep_le_of_pointwise (horizon tail horizonUpper tailUpper : Weights bins)
    (horizon_nonnegative : ∀ bin, 0 ≤ horizon bin) (tail_nonnegative : ∀ bin, 0 ≤ tail bin)
    (horizon_le : ∀ bin, horizon bin ≤ horizonUpper bin) (tail_le : ∀ bin, tail bin ≤ tailUpper bin)
    (bin : Fin bins) :
    backwardStep horizon tail bin ≤ backwardStep horizonUpper tailUpper bin := by
  unfold backwardStep atMost
  exact Finset.sum_le_sum fun other _ =>
    mul_le_mul (horizon_le other) (tail_le other) (tail_nonnegative other)
      ((horizon_nonnegative other).trans (horizon_le other))

/-- Every forward prefix preserves ordered nonnegative bounds. The lists
pair horizons in the same order and have the same length. -/
theorem forwardFold_le_of_pointwise {first firstUpper : Weights bins}
    {horizons horizonsUpper : List (Weights bins)}
    (horizon_le : List.Forall₂ (fun lower upper => ∀ bin, 0 ≤ lower bin ∧ lower bin ≤ upper bin)
      horizons horizonsUpper)
    (first_le : ∀ bin, 0 ≤ first bin ∧ first bin ≤ firstUpper bin) (bin : Fin bins) :
    0 ≤ (horizons.foldl forwardStep first) bin ∧
      (horizons.foldl forwardStep first) bin ≤ (horizonsUpper.foldl forwardStep firstUpper) bin := by
  induction horizon_le generalizing first firstUpper with
  | nil => exact first_le bin
  | @cons horizon horizonUpper rest restUpper ordered _ ih =>
      apply ih
      intro next
      constructor
      · unfold forwardStep atLeast
        exact mul_nonneg (ordered next).1 (Finset.sum_nonneg fun other _ => (first_le other).1)
      · exact forwardStep_le_of_pointwise first horizon firstUpper horizonUpper
          (fun other => (first_le other).1) (fun other => (ordered other).1)
          (fun other => (first_le other).2) (fun other => (ordered other).2) next

/-- Every backward suffix preserves the corresponding ordered bounds. -/
theorem backwardTail_le_of_pointwise {horizons horizonsUpper : List (Weights bins)}
    (horizon_le : List.Forall₂ (fun lower upper => ∀ bin, 0 ≤ lower bin ∧ lower bin ≤ upper bin)
      horizons horizonsUpper) (bin : Fin bins) :
    0 ≤ backwardTail horizons bin ∧ backwardTail horizons bin ≤ backwardTail horizonsUpper bin := by
  induction horizon_le generalizing bin with
  | nil => simp [backwardTail]
  | @cons horizon horizonUpper rest restUpper ordered _ ih =>
      constructor
      · unfold backwardTail backwardStep atMost
        exact Finset.sum_nonneg fun other _ => mul_nonneg (ordered other).1 (ih other).1
      · exact backwardStep_le_of_pointwise horizon (backwardTail rest)
          horizonUpper (backwardTail restUpper) (fun other => (ordered other).1) (fun other => (ih other).1)
          (fun other => (ordered other).2) (fun other => (ih other).2) bin

/-- Normalize only when the lower envelope certifies strictly positive mass. -/
theorem normalizeWeights_from_bounds (weights lower upper : Weights bins)
    (lower_nonnegative : ∀ bin, 0 ≤ lower bin)
    (bounds : ∀ bin, lower bin ≤ weights bin ∧ weights bin ≤ upper bin)
    (positive_lower : 0 < ∑ other, lower other) (bin : Fin bins) :
    lower bin / (∑ other, upper other) ≤ normalizeWeights weights bin ∧
      normalizeWeights weights bin ≤ upper bin / (∑ other, lower other) := by
  have total_lower : (∑ other, lower other) ≤ ∑ other, weights other :=
    Finset.sum_le_sum fun other _ => (bounds other).1
  have total_upper : (∑ other, weights other) ≤ ∑ other, upper other :=
    Finset.sum_le_sum fun other _ => (bounds other).2
  have positive_total := positive_lower.trans_le total_lower
  have weight_nonnegative := (lower_nonnegative bin).trans (bounds bin).1
  constructor
  · calc
      lower bin / (∑ other, upper other) ≤ weights bin / (∑ other, upper other) :=
        div_le_div_of_nonneg_right (bounds bin).1 (positive_total.trans_le total_upper).le
      _ ≤ normalizeWeights weights bin :=
        div_le_div_of_nonneg_left weight_nonnegative positive_total total_upper
  · calc
      normalizeWeights weights bin ≤ weights bin / (∑ other, lower other) :=
        div_le_div_of_nonneg_left weight_nonnegative positive_lower total_lower
      _ ≤ upper bin / (∑ other, lower other) :=
        div_le_div_of_nonneg_right (bounds bin).2 positive_lower.le

/-- Propagate the weight envelopes to the mean on a nonnegative Ma grid.
The sum uses the exact normalized weights, including any zero-mass bins. -/
theorem normalizedMean_from_weight_bounds (age weights lower upper : Weights bins)
    (age_nonnegative : ∀ bin, 0 ≤ age bin) (lower_nonnegative : ∀ bin, 0 ≤ lower bin)
    (bounds : ∀ bin, lower bin ≤ weights bin ∧ weights bin ≤ upper bin)
    (positive_lower : 0 < ∑ bin, lower bin) :
    (∑ bin, age bin * lower bin) / (∑ bin, upper bin) ≤
        (∑ bin, age bin * normalizeWeights weights bin) ∧
      (∑ bin, age bin * normalizeWeights weights bin) ≤
        (∑ bin, age bin * upper bin) / (∑ bin, lower bin) := by
  have normalized := normalizeWeights_from_bounds weights lower upper lower_nonnegative bounds positive_lower
  constructor
  · calc
      _ = ∑ bin, age bin * (lower bin / (∑ other, upper other)) := by
        simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
      _ ≤ _ := Finset.sum_le_sum fun bin _ =>
        mul_le_mul_of_nonneg_left (normalized bin).1 (age_nonnegative bin)
  · calc
      _ ≤ ∑ bin, age bin * (upper bin / (∑ other, lower other)) :=
        Finset.sum_le_sum fun bin _ => mul_le_mul_of_nonneg_left (normalized bin).2 (age_nonnegative bin)
      _ = _ := by simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]

/-- Directed enclosures at a cut give a certified enclosure of the exact
monotone-path marginal once their lower product has positive total mass. -/
theorem pathMarginal_from_cut_bounds (forwardMass : Weights bins) (remaining : List (Weights bins))
    (forwardLower forwardUpper tailLower tailUpper : Weights bins)
    (forward_nonnegative : ∀ bin, 0 ≤ forwardLower bin)
    (tail_nonnegative : ∀ bin, 0 ≤ tailLower bin)
    (forward_bounds : ∀ bin, forwardLower bin ≤ forwardMass bin ∧ forwardMass bin ≤ forwardUpper bin)
    (tail_bounds : ∀ bin, tailLower bin ≤ backwardTail remaining bin ∧
      backwardTail remaining bin ≤ tailUpper bin)
    (positive_lower : 0 < ∑ other, forwardLower other * tailLower other) (bin : Fin bins) :
    forwardLower bin * tailLower bin / (∑ other, forwardUpper other * tailUpper other) ≤
        massAt forwardMass remaining bin / totalPathWeight forwardMass remaining ∧
      massAt forwardMass remaining bin / totalPathWeight forwardMass remaining ≤
        forwardUpper bin * tailUpper bin / (∑ other, forwardLower other * tailLower other) := by
  have product_bounds (other : Fin bins) :
      forwardLower other * tailLower other ≤ forwardMass other * backwardTail remaining other ∧
        forwardMass other * backwardTail remaining other ≤ forwardUpper other * tailUpper other := by
    have forward_nn := (forward_nonnegative other).trans (forward_bounds other).1
    have tail_nn := (tail_nonnegative other).trans (tail_bounds other).1
    exact ⟨mul_le_mul (forward_bounds other).1 (tail_bounds other).1 (tail_nonnegative other) forward_nn,
      mul_le_mul (forward_bounds other).2 (tail_bounds other).2 tail_nn
        (forward_nn.trans (forward_bounds other).2)⟩
  have bounded := normalizeWeights_from_bounds
    (fun other => forwardMass other * backwardTail remaining other)
    (fun other => forwardLower other * tailLower other) (fun other => forwardUpper other * tailUpper other)
    (fun other => mul_nonneg (forward_nonnegative other) (tail_nonnegative other))
    product_bounds positive_lower bin
  rw [normalizeWeights, ← total_eq_cut, ← massAt_eq_product] at bounded
  exact bounded

/-- Ordered horizon envelopes suffice to enclose the selected marginal.
The positive lower partition is an explicit obligation on the supplied bounds. -/
theorem pathMarginal_from_horizon_bounds (first firstLower firstUpper : Weights bins)
    (toCut toCutLower toCutUpper afterCut afterCutLower afterCutUpper : List (Weights bins))
    (first_bounds : ∀ bin, 0 ≤ firstLower bin ∧ firstLower bin ≤ first bin ∧ first bin ≤ firstUpper bin)
    (prefix_lower : List.Forall₂ (fun lower exact => ∀ bin, 0 ≤ lower bin ∧ lower bin ≤ exact bin)
      toCutLower toCut)
    (prefix_upper : List.Forall₂ (fun exact upper => ∀ bin, 0 ≤ exact bin ∧ exact bin ≤ upper bin)
      toCut toCutUpper)
    (suffix_lower : List.Forall₂ (fun lower exact => ∀ bin, 0 ≤ lower bin ∧ lower bin ≤ exact bin)
      afterCutLower afterCut)
    (suffix_upper : List.Forall₂ (fun exact upper => ∀ bin, 0 ≤ exact bin ∧ exact bin ≤ upper bin)
      afterCut afterCutUpper)
    (positive_lower : 0 < ∑ k, (toCutLower.foldl forwardStep firstLower) k * backwardTail afterCutLower k)
    (bin : Fin bins) :
    let lower := fun k => (toCutLower.foldl forwardStep firstLower) k * backwardTail afterCutLower k
    let upper := fun k => (toCutUpper.foldl forwardStep firstUpper) k * backwardTail afterCutUpper k
    let forwardMass := toCut.foldl forwardStep first
    let marginal := massAt forwardMass afterCut bin / totalPathWeight forwardMass afterCut
    lower bin / (∑ k, upper k) ≤ marginal ∧ marginal ≤ upper bin / (∑ k, lower k) := by
  have forward_lower := forwardFold_le_of_pointwise prefix_lower
    (fun k => ⟨(first_bounds k).1, (first_bounds k).2.1⟩)
  have forward_upper := forwardFold_le_of_pointwise prefix_upper
    (fun k => ⟨(first_bounds k).1.trans (first_bounds k).2.1, (first_bounds k).2.2⟩)
  have backward_lower := backwardTail_le_of_pointwise suffix_lower
  have backward_upper := backwardTail_le_of_pointwise suffix_upper
  exact pathMarginal_from_cut_bounds (toCut.foldl forwardStep first) afterCut
    (toCutLower.foldl forwardStep firstLower) (toCutUpper.foldl forwardStep firstUpper)
    (backwardTail afterCutLower) (backwardTail afterCutUpper)
    (fun k => (forward_lower k).1) (fun k => (backward_lower k).1)
    (fun k => ⟨(forward_lower k).2, (forward_upper k).2⟩)
    (fun k => ⟨(backward_lower k).2, (backward_upper k).2⟩) positive_lower bin

end GeoLean.OneStrata.R01.MonotonePath
