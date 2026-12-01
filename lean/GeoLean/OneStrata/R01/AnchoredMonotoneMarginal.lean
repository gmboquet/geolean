import GeoLean.OneStrata.R01.MonotonePath
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Order

/-! Exact support reduction for a monotone marginal between two dated anchors. -/
namespace GeoLean.OneStrata.R01.AnchoredMonotoneMarginal

open MonotonePath
open scoped BigOperators

variable {bins : ℕ}

noncomputable def pointWeight (cell : Fin bins) (mass : ℝ) : Weights bins :=
  fun i => if i = cell then mass else 0

private noncomputable def scaledRow (factor : ℝ) (weights : Weights bins) : Weights bins :=
  fun i => factor * weights i

theorem atLeast_pointWeight (i j : Fin bins) (mass : ℝ) :
    atLeast (pointWeight i mass) j = if j ≤ i then mass else 0 := by
  by_cases h : j ≤ i
  · simp [atLeast, pointWeight, h]
  · simp [atLeast, pointWeight, h]

theorem pointPrefix (olderWeights : Weights bins) (cell : Fin bins) (target : Weights bins) :
    forwardStep (forwardStep olderWeights (pointWeight cell 1)) target =
      scaledRow (atLeast olderWeights cell) (fun i => if i ≤ cell then target i else 0) := by
  funext i
  have hp : forwardStep olderWeights (pointWeight cell 1) = pointWeight cell (atLeast olderWeights cell) := by
    funext j
    by_cases hj : j = cell <;> simp [forwardStep, pointWeight, hj]
  rw [hp]
  simp only [forwardStep, atLeast_pointWeight, scaledRow]
  by_cases hj : i ≤ cell <;> simp [hj, mul_comm]

/-- At a single-cell older anchor, every retained target weight is multiplied
by the same weight of all older paths reaching that anchor. -/
theorem normalizedAfterOlderAnchor (olderWeights : Weights bins) (older : Fin bins)
    (target : Weights bins) (younger : List (Weights bins))
    (positive : 0 < atLeast olderWeights older) :
    normalizeWeights
        (fun i => forwardStep (forwardStep olderWeights (pointWeight older 1)) target i * backwardTail younger i) =
      normalizeWeights (fun i => if i ≤ older then target i * backwardTail younger i else 0) := by
  rw [pointPrefix]
  have h : (fun i => scaledRow (atLeast olderWeights older)
      (fun j => if j ≤ older then target j else 0) i * backwardTail younger i) =
        scaledRow (atLeast olderWeights older)
          (fun i => if i ≤ older then target i * backwardTail younger i else 0) := by
    funext i
    by_cases hi : i ≤ older <;> simp [scaledRow, hi, mul_assoc]
  rw [h]
  funext i
  simp only [normalizeWeights, scaledRow, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ (ne_of_gt positive)

theorem backwardStep_pointWeight (cell current : Fin bins) (mass : ℝ) (tail : Weights bins) :
    backwardStep (pointWeight cell mass) tail current =
      if cell ≤ current then mass * tail cell else 0 := by
  by_cases h : cell ≤ current
  · simp [backwardStep, atMost, pointWeight, h]
  · simp [backwardStep, atMost, pointWeight, h]

theorem backwardStep_add (a b tail : Weights bins) (current : Fin bins) :
    backwardStep (fun i => a i + b i) tail current =
      backwardStep a tail current + backwardStep b tail current := by
  simp only [backwardStep, atMost, add_mul, Finset.sum_add_distrib]

/-- A two-cell younger anchor has precisely the two stated continuations. -/
theorem youngerTwoCell (a b current : Fin bins) (x y : ℝ) (later : List (Weights bins)) :
    backwardTail ((fun i => pointWeight a x i + pointWeight b y i) :: later) current =
      (if a ≤ current then x * backwardTail later a else 0) +
        (if b ≤ current then y * backwardTail later b else 0) := by
  rw [backwardTail, backwardStep_add, backwardStep_pointWeight, backwardStep_pointWeight]

theorem atMost_restrict {small : ℕ} (includeCells : small ≤ bins)
    (weights : Weights bins) (current : Fin small) :
    atMost weights (Fin.castLE includeCells current) =
      atMost (fun i => weights (Fin.castLE includeCells i)) current := by
  classical
  unfold atMost
  symm
  refine Finset.sum_bij (fun i _ => Fin.castLE includeCells i) ?_ ?_ ?_ ?_
  · intro i hi
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.le_iff_val_le_val] using hi
  · intro a _ b _ equal
    exact Fin.ext (congrArg (fun i : Fin bins => i.val) equal)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] at hi
    refine ⟨⟨i.val, lt_of_le_of_lt hi current.isLt⟩, ?_, Fin.ext rfl⟩
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_iff_val_le_val] using hi
  · intro i _
    rfl

/-- A tail that starts within the lower grid cells can use only weights in
those cells. The proof applies to arbitrary values in the omitted cells. -/
theorem backwardTail_restrict {small : ℕ} (includeCells : small ≤ bins)
    (weights : List (Weights bins)) (current : Fin small) :
    backwardTail weights (Fin.castLE includeCells current) =
      backwardTail (weights.map fun row i => row (Fin.castLE includeCells i)) current := by
  induction weights generalizing current with
  | nil => rfl
  | cons row tail ih =>
    simp only [List.map_cons, backwardTail, backwardStep, atMost_restrict includeCells]
    simp only [ih]

abbrev RationalRow (count : ℕ) := Fin count → ℚ

def rationalStep (row next : RationalRow bins) : RationalRow bins :=
  fun current => ∑ i ∈ Finset.univ.filter (· ≤ current), row i * next i

theorem cast_rationalStep (row next : RationalRow bins) (current : Fin bins) :
    (rationalStep row next current : ℝ) =
      backwardStep (fun i => (row i : ℝ)) (fun i => (next i : ℝ)) current := by
  simp [rationalStep, backwardStep, atMost]

/-- A checked rational table can certify the tail a row at a time. -/
inductive TailTable : List (RationalRow bins) → RationalRow bins → Prop
  | empty : TailTable [] (fun _ => 1)
  | step {rows output next} (row : RationalRow bins) (rest : TailTable rows next)
      (calculation : ∀ i, rationalStep row next i = output i) : TailTable (row :: rows) output

theorem TailTable.sound {rows : List (RationalRow bins)} {output : RationalRow bins}
    (checked : TailTable rows output) (current : Fin bins) :
    backwardTail (rows.map fun row i => (row i : ℝ)) current = (output current : ℝ) := by
  induction checked generalizing current with
  | empty => simp [backwardTail]
  | @step rows output next row _ calculation ih =>
    rw [List.map_cons, backwardTail, ← calculation current, cast_rationalStep]
    congr 1
    funext i
    exact ih i

theorem olderFactor_pos {olderWeights : Weights bins} {cell : Fin bins}
    (nonnegative : ∀ i, 0 ≤ olderWeights i) (inhabited : 0 < olderWeights cell) :
    0 < atLeast olderWeights cell := by
  unfold atLeast
  exact Finset.sum_pos' (fun i _ => nonnegative i) ⟨cell, by simp, inhabited⟩

theorem extendOlderWitness {current row : Weights bins} {cell : Fin bins}
    (current_nonnegative : ∀ i, 0 ≤ current i) (current_positive : 0 < current cell)
    (row_nonnegative : ∀ i, 0 ≤ row i) (row_positive : 0 < row cell) :
    (∀ i, 0 ≤ forwardStep current row i) ∧ 0 < forwardStep current row cell := by
  constructor
  · intro i
    exact mul_nonneg (row_nonnegative i) (Finset.sum_nonneg fun j _ => current_nonnegative j)
  · exact mul_pos row_positive (olderFactor_pos current_nonnegative current_positive)

theorem olderRoster_factor_pos (first : Weights bins) (rows : List (Weights bins))
    (cell : Fin bins) (first_nonnegative : ∀ i, 0 ≤ first i) (first_positive : 0 < first cell)
    (nonnegative : ∀ row ∈ rows, ∀ i, 0 ≤ row i)
    (positive : ∀ row ∈ rows, 0 < row cell) :
    0 < atLeast (rows.foldl forwardStep first) cell := by
  induction rows generalizing first with
  | nil => exact olderFactor_pos first_nonnegative first_positive
  | cons row remaining ih =>
    have joined := extendOlderWitness first_nonnegative first_positive
      (nonnegative row (List.mem_cons_self ..)) (positive row (List.mem_cons_self ..))
    exact ih _ joined.1 joined.2
      (fun next member => nonnegative next (List.mem_cons_of_mem _ member))
      (fun next member => positive next (List.mem_cons_of_mem _ member))

theorem conditionedCut_eq_reduced (olderWeights : Weights bins) (older youngA youngB : Fin bins)
    (target : Weights bins) (remaining : List (Weights bins)) (a b : ℝ)
    (positive : 0 < atLeast olderWeights older) :
    normalizeWeights (fun i => forwardStep (forwardStep olderWeights (pointWeight older 1)) target i *
      backwardTail ((fun j => pointWeight youngA a j + pointWeight youngB b j) :: remaining) i) =
    normalizeWeights (fun i => if i ≤ older then target i *
      ((if youngA ≤ i then a * backwardTail remaining youngA else 0) +
       (if youngB ≤ i then b * backwardTail remaining youngB else 0)) else 0) := by
  rw [normalizedAfterOlderAnchor _ _ _ _ positive]
  simp only [youngerTwoCell]

/-- If all omitted cells have zero mass, normalization on a small selected
grid is exactly normalization on the original grid. -/
theorem normalize_on_grid {small : ℕ} (embed : Fin small ↪ Fin bins)
    (full : Weights bins) (selected : RationalRow small)
    (agree : ∀ i, full (embed i) = (selected i : ℝ))
    (omitted : ∀ j, (∀ i, embed i ≠ j) → full j = 0) (i : Fin small) :
    normalizeWeights full (embed i) = ((selected i / ∑ j, selected j : ℚ) : ℝ) := by
  classical
  have total : (∑ j, full j) = ((∑ j, selected j : ℚ) : ℝ) := by
    calc
      ∑ j, full j = ∑ j ∈ (Finset.univ.map embed), full j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) ?_
        intro j _ missing
        exact omitted j (fun k equal => missing (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, equal⟩))
      _ = _ := by simp [Finset.sum_map, agree]
  rw [normalizeWeights, agree, total, Rat.cast_div]

def ohridGrid : Fin 4 ↪ Fin 7000 where
  toFun i := ⟨4 + i.val, by omega⟩
  inj' := by
    intro a b equal
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun i : Fin 7000 => i.val) equal)

def ohridReduced (target : RationalRow 4) (later : RationalRow 6) : RationalRow 4 :=
  fun i => target i * (13 / 18 * later 4 + if i = 0 then 0 else 5 / 18 * later 5)

/-- Original Lake Ohrid R01 anchor supports reduce to the four cells 4–7. This
statement is conditional on the host-selected projection of the original
rows, whose IEEE words and indices are checked separately. -/
theorem ohridFourCellMarginal (olderWeights target : Weights 7000) (later : List (Weights 7000))
    (source : List (RationalRow 6)) (targetSource : RationalRow 4) (tail : RationalRow 6)
    (older_positive : 0 < atLeast olderWeights 7)
    (target_source : ∀ i, target (ohridGrid i) = (targetSource i : ℝ))
    (tail_source : (later.map fun row j => row (Fin.castLE (by decide : 6 ≤ 7000) j)) =
      (source.map fun row j => (row j : ℝ)))
    (table : TailTable source tail) (i : Fin 4) :
    normalizeWeights (fun j => forwardStep (forwardStep olderWeights (pointWeight 7 1)) target j *
      backwardTail ((fun k => pointWeight 4 (13 / 18) k + pointWeight 5 (5 / 18) k) :: later) j)
      (ohridGrid i) = ((ohridReduced targetSource tail i / ∑ k, ohridReduced targetSource tail k : ℚ) : ℝ) := by
  rw [conditionedCut_eq_reduced _ _ _ _ _ _ _ _ older_positive]
  have h4 : backwardTail later 4 = (tail 4 : ℝ) := by
    change backwardTail later (Fin.castLE (by decide : 6 ≤ 7000) (4 : Fin 6)) = _
    rw [backwardTail_restrict, tail_source]
    exact table.sound 4
  have h5 : backwardTail later 5 = (tail 5 : ℝ) := by
    change backwardTail later (Fin.castLE (by decide : 6 ≤ 7000) (5 : Fin 6)) = _
    rw [backwardTail_restrict, tail_source]
    exact table.sound 5
  rw [h4, h5]
  refine normalize_on_grid ohridGrid _ _ ?_ ?_ i
  · intro j
    have a : (4 : Fin 7000) ≤ ohridGrid j := by change 4 ≤ 4 + j.val; omega
    have b : ohridGrid j ≤ (7 : Fin 7000) := by change 4 + j.val ≤ 7; omega
    have pick : (5 : Fin 7000) ≤ ohridGrid j ↔ j ≠ 0 := by
      change 5 ≤ 4 + j.val ↔ j ≠ 0
      constructor
      · intro h same
        subst j
        simp at h
      · intro h
        have different : j.val ≠ 0 := fun equal => h (Fin.ext equal)
        omega
    simp only [if_pos a, if_pos b, pick, target_source, ohridReduced, Rat.cast_mul, Rat.cast_add,
      Rat.cast_div, Rat.cast_ofNat]
    by_cases same : j = 0 <;> simp [same]
  · intro j omitted
    have outside : j.val < 4 ∨ 7 < j.val := by
      by_contra! inside
      have upper : j.val - 4 < 4 := by omega
      have matchGrid : ohridGrid ⟨j.val - 4, upper⟩ = j := by
        apply Fin.ext
        change 4 + (j.val - 4) = j.val
        omega
      exact omitted _ matchGrid
    rcases outside with low | high
    · have ha : ¬ (4 : Fin 7000) ≤ j := by change ¬4 ≤ j.val; omega
      have hb : ¬ (5 : Fin 7000) ≤ j := by change ¬5 ≤ j.val; omega
      simp [ha, hb]
    · have h : ¬ j ≤ (7 : Fin 7000) := by change ¬j.val ≤ 7; omega
      simp [h]

theorem ohridOutsideZero (olderWeights target : Weights 7000) (later : List (Weights 7000))
    (older_positive : 0 < atLeast olderWeights 7) (i : Fin 7000)
    (outside : i.val < 4 ∨ 7 < i.val) :
    normalizeWeights (fun j => forwardStep (forwardStep olderWeights (pointWeight 7 1)) target j *
      backwardTail ((fun k => pointWeight 4 (13 / 18) k + pointWeight 5 (5 / 18) k) :: later) j) i = 0 := by
  rw [conditionedCut_eq_reduced _ _ _ _ _ _ _ _ older_positive]
  rcases outside with low | high
  · have ha : ¬ (4 : Fin 7000) ≤ i := by change ¬4 ≤ i.val; omega
    have hb : ¬ (5 : Fin 7000) ≤ i := by change ¬5 ≤ i.val; omega
    simp [normalizeWeights, ha, hb]
  · have h : ¬ i ≤ (7 : Fin 7000) := by change ¬i.val ≤ 7; omega
    simp [normalizeWeights, h]

end GeoLean.OneStrata.R01.AnchoredMonotoneMarginal
