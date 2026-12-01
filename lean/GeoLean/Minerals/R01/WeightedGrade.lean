import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Data.List.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact sorted-threshold weighted grade for positive dry-mass intervals. -/

namespace GeoLean.Minerals.R01.WeightedGrade

variable {ι K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

structure Block (K : Type) where
  massLower : K
  massUpper : K
  gradeLower : K
  gradeUpper : K

def Block.valid (block : Block K) : Prop :=
  0 < block.massLower ∧ block.massLower ≤ block.massUpper ∧
    block.gradeLower ≤ block.gradeUpper

def Block.admits (block : Block K) (mass grade : K) : Prop :=
  block.massLower ≤ mass ∧ mass ≤ block.massUpper ∧
    block.gradeLower ≤ grade ∧ grade ≤ block.gradeUpper

def sumBy (value : ι → K) (rows : List ι) : K := (rows.map value).sum

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] private theorem sumBy_nil (value : ι → K) : sumBy value [] = 0 := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] private theorem sumBy_cons (value : ι → K) (first : ι) (rest : List ι) :
    sumBy value (first :: rest) = value first + sumBy value rest := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
@[simp] private theorem sumBy_append (value : ι → K) (first rest : List ι) :
    sumBy value (first ++ rest) = sumBy value first + sumBy value rest := by
  simp [sumBy, List.sum_append]

private theorem sumBy_mono {first second : ι → K} {rows : List ι}
    (h : ∀ row ∈ rows, first row ≤ second row) : sumBy first rows ≤ sumBy second rows := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [sumBy_cons]
    exact add_le_add (h row (by simp)) (ih fun i hi => h i (List.mem_cons_of_mem row hi))

private theorem sumBy_nonneg {value : ι → K} {rows : List ι}
    (h : ∀ row ∈ rows, 0 ≤ value row) : 0 ≤ sumBy value rows := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simpa only [sumBy_cons] using
      add_nonneg (h row (by simp)) (ih fun i hi => h i (List.mem_cons_of_mem row hi))

private theorem sumBy_pos {value : ι → K} {rows : List ι}
    (nonempty : rows ≠ []) (positive : ∀ row ∈ rows, 0 < value row) :
    0 < sumBy value rows := by
  cases rows with
  | nil => contradiction
  | cons row rest =>
    simpa only [sumBy_cons] using
      add_pos_of_pos_of_nonneg (positive row (by simp))
        (sumBy_nonneg fun i hi => (positive i (List.mem_cons_of_mem row hi)).le)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sumBy_perm {first second : List ι} (h : first.Perm second) (value : ι → K) :
    sumBy value first = sumBy value second := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y rest => simp [add_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def mean (rows : List ι) (mass grade : ι → K) : K :=
  sumBy (fun row => grade row * mass row) rows / sumBy mass rows

structure Totals (K : Type) where
  mass : K
  weighted : K

def Totals.mean (totals : Totals K) : K := totals.weighted / totals.mass

def initial (grade lower : ι → K) (rows : List ι) : Totals K :=
  ⟨sumBy lower rows, sumBy (fun row => grade row * lower row) rows⟩

def raiseWeight (grade lower upper : ι → K) (totals : Totals K) (row : ι) : Totals K :=
  let difference := upper row - lower row
  ⟨totals.mass + difference, totals.weighted + grade row * difference⟩

/-- The all-low state followed by one weight raised at each position. -/
def scan (grade lower upper : ι → K) (current : Totals K) : List ι → List (Totals K)
  | [] => [current]
  | row :: rest => current :: scan grade lower upper (raiseWeight grade lower upper current row) rest

def atCut (grade lower upper : ι → K) (first rest : List ι) : Totals K :=
  ⟨sumBy upper first + sumBy lower rest,
    sumBy (fun row => grade row * upper row) first +
      sumBy (fun row => grade row * lower row) rest⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem initial_eq_cut (grade lower upper : ι → K) (rows : List ι) :
    initial grade lower rows = atCut grade lower upper [] rows := by
  simp [initial, atCut]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem raise_cut (grade lower upper : ι → K) (leading : List ι) (row : ι)
    (rest : List ι) :
    raiseWeight grade lower upper (atCut grade lower upper leading (row :: rest)) row =
      atCut grade lower upper (leading ++ [row]) rest := by
  simp only [raiseWeight, atCut, sumBy_cons, sumBy_append, sumBy_nil, add_zero]
  congr 1 <;> ring

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem scan_cuts (grade lower upper : ι → K) (leading rows : List ι) (totals : Totals K) :
    totals ∈ scan grade lower upper (atCut grade lower upper leading rows) rows ↔
      ∃ first rest, rows = first ++ rest ∧ totals = atCut grade lower upper (leading ++ first) rest := by
  induction rows generalizing leading with
  | nil =>
    constructor
    · intro member
      exact ⟨[], [], rfl, by simpa [scan] using member⟩
    · rintro ⟨first, rest, same, value⟩
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp same.symm
      simpa [scan] using value
  | cons row rows ih =>
    rw [scan, List.mem_cons, raise_cut, ih]
    constructor
    · rintro (rfl | ⟨first, rest, rfl, eq⟩)
      · exact ⟨[], row :: rows, rfl, by simp⟩
      · exact ⟨row :: first, rest, rfl, by simpa [List.append_assoc] using eq⟩
    · rintro ⟨first, rest, same, value⟩
      cases first with
      | nil =>
        left
        simp only [List.nil_append] at same value
        subst rest
        simpa only [List.append_nil] using value
      | cons head first =>
        right
        change row :: rows = head :: (first ++ rest) at same
        injection same with h eq
        subst head
        exact ⟨first, rest, eq, by simpa [List.append_assoc] using value⟩

private def minimumFrom (first : K) (rest : List K) : K := rest.foldl min first

omit [Field K] [IsStrictOrderedRing K] in
private theorem minimumFrom_spec (first : K) (rest : List K) :
    minimumFrom first rest ∈ first :: rest ∧
      ∀ value ∈ first :: rest, minimumFrom first rest ≤ value := by
  induction rest generalizing first with
  | nil => simp [minimumFrom]
  | cons next rest ih =>
    change (minimumFrom (min first next) rest ∈ first :: next :: rest) ∧
      ∀ value ∈ first :: next :: rest, minimumFrom (min first next) rest ≤ value
    obtain ⟨member, lower⟩ := ih (min first next)
    have start := lower (min first next) (by simp)
    refine ⟨?_, ?_⟩
    · rcases List.mem_cons.mp member with equal | tail
      · rcases le_total first next with h | h
        · exact List.mem_cons.mpr (.inl (equal.trans (min_eq_left h)))
        · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (equal.trans (min_eq_right h)))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ tail)
    · intro value member
      rcases List.mem_cons.mp member with rfl | member
      · exact start.trans (min_le_left _ _)
      · rcases List.mem_cons.mp member with rfl | member
        · exact start.trans (min_le_right _ _)
        · exact lower _ (List.mem_cons_of_mem _ member)

private def firstMean (grade lower : ι → K) (rows : List ι) : K :=
  (initial grade lower rows).mean

def prefixMeans (grade lower upper : ι → K) (rows : List ι) : List K :=
  (scan grade lower upper (initial grade lower rows) rows).map Totals.mean

def minimumOn (grade lower upper : ι → K) (rows : List ι) : K :=
  minimumFrom (firstMean grade lower rows) (prefixMeans grade lower upper rows).tail

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem first_and_tail (grade lower upper : ι → K) (rows : List ι) :
    firstMean grade lower rows :: (prefixMeans grade lower upper rows).tail =
      prefixMeans grade lower upper rows := by
  cases rows <;> rfl

omit [IsStrictOrderedRing K] in
private theorem minimumOn_spec (grade lower upper : ι → K) (rows : List ι) :
    minimumOn grade lower upper rows ∈ prefixMeans grade lower upper rows ∧
    ∀ value ∈ prefixMeans grade lower upper rows, minimumOn grade lower upper rows ≤ value := by
  simpa only [minimumOn, first_and_tail] using
    minimumFrom_spec (firstMean grade lower rows) (prefixMeans grade lower upper rows).tail

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Each scanned mean is exactly the grade with all prefix masses at their upper endpoint
    and all remaining masses at their lower endpoint. -/
theorem prefixMeans_exact (grade lower upper : ι → K) (rows : List ι) (value : K) :
    value ∈ prefixMeans grade lower upper rows ↔
      ∃ first rest, rows = first ++ rest ∧ value = (atCut grade lower upper first rest).mean := by
  constructor
  · rw [prefixMeans, List.mem_map]
    rintro ⟨totals, member, rfl⟩
    rw [initial_eq_cut grade lower upper] at member
    obtain ⟨first, rest, eq, rfl⟩ := (scan_cuts grade lower upper [] rows totals).mp member
    exact ⟨first, rest, eq, rfl⟩
  · rintro ⟨first, rest, eq, rfl⟩
    rw [prefixMeans, List.mem_map]
    refine ⟨atCut grade lower upper first rest, ?_, rfl⟩
    rw [initial_eq_cut grade lower upper]
    exact (scan_cuts grade lower upper [] rows _).mpr ⟨first, rest, eq, rfl⟩

omit [Field K] [IsStrictOrderedRing K] in
private theorem threshold_cut (grade : ι → K) (threshold : K) {rows : List ι}
    (sorted : rows.Pairwise (fun a b => grade a ≤ grade b)) :
    ∃ first rest, rows = first ++ rest ∧
      (∀ row ∈ first, grade row ≤ threshold) ∧ (∀ row ∈ rest, threshold ≤ grade row) := by
  induction rows with
  | nil => exact ⟨[], [], rfl, by simp, by simp⟩
  | cons row rows ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : grade row ≤ threshold
    · obtain ⟨first, rest, eq, low, high⟩ := ih tail
      exact ⟨row :: first, rest, congrArg (List.cons row) eq,
        fun i hi => (List.mem_cons.mp hi).elim (fun same => same ▸ h) (low i), high⟩
    · have h' := (lt_of_not_ge h).le
      exact ⟨[], row :: rows, rfl, by simp,
        fun i hi => (List.mem_cons.mp hi).elim (fun same => same ▸ h')
          (fun mem => h'.trans (head i mem))⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sumBy_shift (grade mass : ι → K) (shift : K) (rows : List ι) :
    sumBy (fun row => (grade row - shift) * mass row) rows =
      sumBy (fun row => grade row * mass row) rows - shift * sumBy mass rows := by
  induction rows with
  | nil => simp
  | cons row rest ih => simp only [sumBy_cons, ih]; ring

private theorem cut_mass_positive (grade lower upper : ι → K) {first rest : List ι}
    (nonempty : first ++ rest ≠ []) (weights : ∀ row ∈ first ++ rest,
      0 < lower row ∧ lower row ≤ upper row) :
    0 < (atCut grade lower upper first rest).mass := by
  have low : ∀ row ∈ first, lower row ≤ upper row :=
    fun row member => (weights row (List.mem_append_left _ member)).2
  simp only [atCut]
  have base := sumBy_pos nonempty (fun row member => (weights row member).1)
  rw [sumBy_append] at base
  exact lt_of_lt_of_le base (add_le_add_right (sumBy_mono low) _)

/-- The minimum over all sorted prefixes bounds every admissible mixture.
    Use its actual mean as the separating threshold. Below that threshold an
    upper mass gives the smallest signed residual, and above it a lower mass does. -/
theorem minimumOn_lower_bound (grade lower upper mass actualGrade : ι → K) {rows : List ι}
    (nonempty : rows ≠ []) (sorted : rows.Pairwise (fun a b => grade a ≤ grade b))
    (inputs : ∀ row ∈ rows,
      (0 < lower row ∧ lower row ≤ mass row ∧ mass row ≤ upper row) ∧ grade row ≤ actualGrade row) :
    minimumOn grade lower upper rows ≤ mean rows mass actualGrade := by
  let threshold := mean rows mass actualGrade
  have totalPositive : 0 < sumBy mass rows := sumBy_pos nonempty fun row member =>
    ((inputs row member).1.1).trans_le (inputs row member).1.2.1
  have zero : sumBy (fun row => (actualGrade row - threshold) * mass row) rows = 0 := by
    rw [sumBy_shift]
    have eq : threshold * sumBy mass rows = sumBy (fun row => actualGrade row * mass row) rows :=
      (div_mul_cancel₀ _ (ne_of_gt totalPositive))
    rw [eq, sub_self]
  obtain ⟨first, rest, split, below, above⟩ := threshold_cut grade threshold sorted
  have opened : ∀ row ∈ first ++ rest,
      (0 < lower row ∧ lower row ≤ mass row ∧ mass row ≤ upper row) ∧ grade row ≤ actualGrade row :=
    by rwa [← split]
  have low : ∀ row ∈ first, (grade row - threshold) * upper row ≤
      (actualGrade row - threshold) * mass row := by
    intro row member
    obtain ⟨⟨h, l, u⟩, g⟩ := opened row (List.mem_append_left _ member)
    exact (mul_le_mul_of_nonpos_left u (sub_nonpos.mpr (below row member))).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right g _) (h.le.trans l))
  have high : ∀ row ∈ rest, (grade row - threshold) * lower row ≤
      (actualGrade row - threshold) * mass row := by
    intro row member
    obtain ⟨⟨h, l, _⟩, g⟩ := opened row (List.mem_append_right _ member)
    exact (mul_le_mul_of_nonneg_left l (sub_nonneg.mpr (above row member))).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_right g _) (h.le.trans l))
  have residual := add_le_add (sumBy_mono low) (sumBy_mono high)
  rw [← sumBy_append, ← split, zero, sumBy_shift, sumBy_shift] at residual
  have massPositive : 0 < (atCut grade lower upper first rest).mass :=
    cut_mass_positive grade lower upper (by rwa [← split]) fun row member =>
      let a := (opened row member).1
      ⟨a.1, a.2.1.trans a.2.2⟩
  have candidateBound : (atCut grade lower upper first rest).mean ≤ threshold := by
    apply (div_le_iff₀ massPositive).2
    simp only [atCut]
    linarith only [residual]
  have member := (prefixMeans_exact grade lower upper rows _).mpr ⟨first, rest, split, rfl⟩
  exact ((minimumOn_spec grade lower upper rows).2 _ member).trans candidateBound

omit [IsStrictOrderedRing K] in
/-- The lower endpoint is attained by one of the endpoint assignments it scans. -/
theorem minimumOn_attained (grade lower upper : ι → K) (rows : List ι) :
    ∃ first rest, rows = first ++ rest ∧
      minimumOn grade lower upper rows = (atCut grade lower upper first rest).mean :=
  (prefixMeans_exact grade lower upper rows _).mp (minimumOn_spec grade lower upper rows).1


private def key (grade tieLower tieUpper : ι → K) (row : ι) : K ×ₗ (K ×ₗ K) :=
  toLex (grade row, toLex (tieLower row, tieUpper row))

private def keyLe (grade tieLower tieUpper : ι → K) (a b : ι) : Bool :=
  decide (grade a < grade b ∨ grade a = grade b ∧
    (tieLower a < tieLower b ∨ tieLower a = tieLower b ∧ tieUpper a ≤ tieUpper b))

omit [Field K] [IsStrictOrderedRing K] in
private theorem keyLe_iff (grade tieLower tieUpper : ι → K) (a b : ι) :
    keyLe grade tieLower tieUpper a b = true ↔
      key grade tieLower tieUpper a ≤ key grade tieLower tieUpper b := by
  simp [keyLe, key, Prod.Lex.toLex_le_toLex]

private def ordered (grade tieLower tieUpper : ι → K) (rows : List ι) : List ι :=
  -- The registered roster is bounded. Stable insertion sort reduces in the kernel.
  rows.insertionSort (fun a b => keyLe grade tieLower tieUpper a b = true)

omit [Field K] [IsStrictOrderedRing K] in
private theorem ordered_perm (grade tieLower tieUpper : ι → K) (rows : List ι) :
    (ordered grade tieLower tieUpper rows).Perm rows := List.perm_insertionSort _ _

omit [Field K] [IsStrictOrderedRing K] in
private theorem ordered_sorted (grade tieLower tieUpper : ι → K) (rows : List ι) :
    (ordered grade tieLower tieUpper rows).Pairwise (fun a b => grade a ≤ grade b) := by
  unfold ordered
  let order := keyLe_iff grade tieLower tieUpper
  letI : IsTrans ι (fun a b => keyLe grade tieLower tieUpper a b = true) :=
    ⟨fun a b c ab bc => (order a c).mpr (le_trans ((order a b).mp ab) ((order b c).mp bc))⟩
  letI : IsTotal ι (fun a b => keyLe grade tieLower tieUpper a b = true) :=
    ⟨fun a b => (le_total (key grade tieLower tieUpper a) (key grade tieLower tieUpper b)).imp
      (order a b).mpr (order b a).mpr⟩
  apply List.Pairwise.imp (R := fun a b => keyLe grade tieLower tieUpper a b = true)
  · intro a b h
    exact Prod.Lex.monotone_fst (key grade tieLower tieUpper a)
      (key grade tieLower tieUpper b) ((order a b).mp h)
  exact List.sorted_insertionSort _ rows

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mean_perm {before after : List ι} (same : before.Perm after)
    (mass grade : ι → K) : mean before mass grade = mean after mass grade := by
  simp only [mean, sumBy_perm same]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem sumBy_neg (value : ι → K) (rows : List ι) :
    sumBy (fun row => -value row) rows = -sumBy value rows := by
  induction rows with
  | nil => simp
  | cons row rest ih => simp [ih, neg_add_rev, add_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mean_neg (rows : List ι) (mass grade : ι → K) :
    mean rows mass (fun row => -grade row) = -mean rows mass grade := by
  simp [mean, neg_mul, sumBy_neg, neg_div]

private def Totals.negateWeighted (s : Totals K) : Totals K := ⟨s.mass, -s.weighted⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem scan_neg (grade lower upper : ι → K) (current : Totals K) (rows : List ι) :
    scan (fun row => -grade row) lower upper current.negateWeighted rows =
      (scan grade lower upper current rows).map Totals.negateWeighted := by
  induction rows generalizing current with
  | nil => rfl
  | cons row rest ih =>
    simp only [scan, List.map_cons]
    congr 1
    rw [← ih]
    congr 1
    simp [raiseWeight, Totals.negateWeighted, neg_mul, neg_add_rev, add_comm]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem prefixMeans_neg (grade lower upper : ι → K) (rows : List ι) :
    prefixMeans (fun row => -grade row) lower upper rows =
      (prefixMeans grade lower upper rows).map Neg.neg := by
  have init : initial (fun row => -grade row) lower rows =
      (initial grade lower rows).negateWeighted := by
    simp [initial, Totals.negateWeighted, neg_mul, sumBy_neg]
  unfold prefixMeans
  rw [init, scan_neg]
  simp [List.map_map, Function.comp_def, Totals.mean, Totals.negateWeighted, neg_div]

def maximumOn (grade lower upper : ι → K) (rows : List ι) : K :=
  (prefixMeans grade lower upper rows).tail.foldl max (firstMean grade lower rows)

private theorem foldl_neg_max (first : K) (rows : List K) :
    (rows.map Neg.neg).foldl min (-first) = -(rows.foldl max first) := by
  induction rows generalizing first with
  | nil => rfl
  | cons row rest ih =>
    have eq : min (-first) (-row) = -max first row := by
      rcases le_total first row with h | h
      · rw [min_eq_right (neg_le_neg h), max_eq_right h]
      · rw [min_eq_left (neg_le_neg h), max_eq_left h]
    simpa only [List.map_cons, List.foldl_cons, eq] using ih (max first row)

private theorem maximum_neg (grade lower upper : ι → K) (rows : List ι) :
    minimumOn (fun row => -grade row) lower upper rows = -maximumOn grade lower upper rows := by
  have initialMean : firstMean (fun row => -grade row) lower rows = -(firstMean grade lower rows) :=
    mean_neg rows lower grade
  simp only [minimumOn, maximumOn, minimumFrom, prefixMeans_neg, initialMean]
  rw [← List.map_tail, foldl_neg_max]

private theorem maximumOn_upper_bound (grade lower upper mass actualGrade : ι → K) {rows : List ι}
    (nonempty : rows ≠ []) (sorted : rows.Pairwise (fun a b => -grade a ≤ -grade b))
    (inputs : ∀ row ∈ rows,
      (0 < lower row ∧ lower row ≤ mass row ∧ mass row ≤ upper row) ∧ actualGrade row ≤ grade row) :
    mean rows mass actualGrade ≤ maximumOn grade lower upper rows := by
  have result := minimumOn_lower_bound (fun row => -grade row) lower upper mass
    (fun row => -actualGrade row) nonempty sorted fun row member =>
      ⟨(inputs row member).1, neg_le_neg (inputs row member).2⟩
  rw [maximum_neg, mean_neg] at result
  exact neg_le_neg_iff.mp result

private theorem maximumOn_attained (grade lower upper : ι → K) (rows : List ι) :
    ∃ first rest, rows = first ++ rest ∧
      maximumOn grade lower upper rows = (atCut grade lower upper first rest).mean := by
  obtain ⟨first, rest, split, value⟩ := minimumOn_attained (fun row => -grade row) lower upper rows
  have cutNeg : (atCut (fun row => -grade row) lower upper first rest).mean =
      -(atCut grade lower upper first rest).mean := by
    simp only [atCut, Totals.mean, neg_mul, sumBy_neg]
    rw [← neg_div]
    congr 1
    ring
  rw [maximum_neg, cutNeg] at value
  exact ⟨first, rest, split, neg_injective value⟩

private def lowerRows (block : ι → Block K) (rows : List ι) :=
  ordered (fun row => (block row).gradeLower) (fun row => (block row).massLower)
    (fun row => (block row).massUpper) rows

private def upperRows (block : ι → Block K) (rows : List ι) :=
  ordered (fun row => -(block row).gradeUpper) (fun row => -(block row).massLower)
    (fun row => -(block row).massUpper) rows

/-- Lower order is ascending by (grade lower, mass lower, mass upper).
    Upper order is descending by (grade upper, mass lower, mass upper).
    Each scan starts with all low masses and updates total mass and the weighted
    numerator by one mass difference before considering the next quotient. -/
def compute (rows : List ι) (block : ι → Block K) : K × K :=
  let lower := fun row => (block row).massLower
  let upper := fun row => (block row).massUpper
  (minimumOn (fun row => (block row).gradeLower) lower upper (lowerRows block rows),
    maximumOn (fun row => (block row).gradeUpper) lower upper (upperRows block rows))

/-- On nonempty support with positive dry-mass lower bounds, the exact two
    scans enclose every realization in the independent grade and mass boxes. -/
theorem compute_encloses (rows : List ι) (block : ι → Block K) (mass grade : ι → K)
    (nonempty : rows ≠ [])
    (input : ∀ row ∈ rows, (block row).valid ∧ (block row).admits (mass row) (grade row)) :
    (compute rows block).1 ≤ mean rows mass grade ∧
      mean rows mass grade ≤ (compute rows block).2 := by
  have lowPerm : (lowerRows block rows).Perm rows := ordered_perm _ _ _ _
  have highPerm : (upperRows block rows).Perm rows := ordered_perm _ _ _ _
  have lowNonempty : lowerRows block rows ≠ [] := fun h => nonempty (List.Perm.nil_eq (h ▸ lowPerm)).symm
  have highNonempty : upperRows block rows ≠ [] := fun h => nonempty (List.Perm.nil_eq (h ▸ highPerm)).symm
  constructor
  · rw [← mean_perm lowPerm mass grade]
    apply minimumOn_lower_bound _ _ _ _ _ lowNonempty (ordered_sorted _ _ _ _)
    intro row member
    have h := input row (lowPerm.mem_iff.mp member)
    exact ⟨⟨h.1.1, h.2.1, h.2.2.1⟩, h.2.2.2.1⟩
  · rw [← mean_perm highPerm mass grade]
    apply maximumOn_upper_bound _ _ _ _ _ highNonempty (ordered_sorted _ _ _ _)
    intro row member
    have h := input row (highPerm.mem_iff.mp member)
    exact ⟨⟨h.1.1, h.2.1, h.2.2.1⟩, h.2.2.2.2⟩

/-- Both extrema are attained by the selected endpoint-admissible prefix assignments.
    The order within a group of identical sort keys cannot alter the extrema. -/
theorem compute_attained (rows : List ι) (block : ι → Block K) :
    let lower := fun row => (block row).massLower
    let upper := fun row => (block row).massUpper
    (∃ first rest, lowerRows block rows = first ++ rest ∧
      (compute rows block).1 =
        (atCut (fun row => (block row).gradeLower) lower upper first rest).mean) ∧
    (∃ first rest, upperRows block rows = first ++ rest ∧
      (compute rows block).2 =
        (atCut (fun row => (block row).gradeUpper) lower upper first rest).mean) := by
  exact ⟨minimumOn_attained _ _ _ _, maximumOn_attained _ _ _ _⟩

#print axioms prefixMeans_exact
#print axioms compute_encloses
#print axioms compute_attained

section DevelopmentControl

/-! Exact arithmetic on the mass/grade columns of SciCert's manufactured R01
control, after clipping to volumes of 1 m³ and 2 m³. -/

private def controlBlocks (right : Bool) : Block ℚ :=
  if right then ⟨1000, 2000, 2 / 5, 1 / 2⟩ else ⟨1000, 2000, 1 / 10, 1 / 5⟩

private def changedFacies (right : Bool) : Block ℚ :=
  if right then controlBlocks true else ⟨1000, 2000, 0, 0⟩

theorem manufactured_control_bounds :
    compute [false, true] controlBlocks = (1 / 5, 2 / 5) := by
  norm_num [compute, lowerRows, upperRows, ordered, keyLe, List.insertionSort, List.orderedInsert,
    minimumOn, maximumOn, minimumFrom, firstMean, prefixMeans, initial, scan,
    raiseWeight, Totals.mean, min_def, max_def, controlBlocks]

theorem changed_facies_bounds :
    compute [false, true] changedFacies = (2 / 15, 1 / 3) := by
  norm_num [compute, lowerRows, upperRows, ordered, keyLe, List.insertionSort, List.orderedInsert,
    minimumOn, maximumOn, minimumFrom, firstMean, prefixMeans, initial, scan,
    raiseWeight, Totals.mean, min_def, max_def, changedFacies, controlBlocks]

/-- The two uniform choices miss the mixed-prefix maximum, even with grades
    fixed at their upper endpoints. -/
theorem uniform_endpoints_do_not_enclose :
    let upperGrade := fun row => (controlBlocks row).gradeUpper
    let mixedMass := fun row =>
      if row then (controlBlocks row).massUpper else (controlBlocks row).massLower
    let mixed := mean [false, true] mixedMass upperGrade
    mean [false, true] (fun row => (controlBlocks row).massLower) upperGrade < mixed ∧
    mean [false, true] (fun row => (controlBlocks row).massUpper) upperGrade < mixed ∧
    mixed = (compute [false, true] controlBlocks).2 := by
  rw [manufactured_control_bounds]
  norm_num [mean, controlBlocks]

#print axioms manufactured_control_bounds
#print axioms changed_facies_bounds
#print axioms uniform_endpoints_do_not_enclose

end DevelopmentControl

end GeoLean.Minerals.R01.WeightedGrade
