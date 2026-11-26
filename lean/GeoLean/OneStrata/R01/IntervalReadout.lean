import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-! Mass checks for the finite-grid age intervals reported by OneStrata.

The weights denote the exact values represented by a supplied marginal. The
origin of that marginal and any error relative to the ideal posterior belong
to its own source correspondence. Coverage against independent observations
requires empirical validation.
-/

namespace GeoLean.OneStrata.R01.IntervalReadout

open scoped BigOperators

structure AgeBand where
  younger : ℚ
  older : ℚ
  deriving DecidableEq

abbrev AgeBand.Contains (band : AgeBand) (age : ℚ) : Prop :=
  band.younger ≤ age ∧ age ≤ band.older

/-- Intersect the reported band with an externally supplied fixed-age support.
A reversed result has empty support. -/
def AgeBand.clip (band fixed : AgeBand) : AgeBand :=
  ⟨max band.younger fixed.younger, min band.older fixed.older⟩

theorem AgeBand.clip_contains_iff (band fixed : AgeBand) (age : ℚ) :
    (band.clip fixed).Contains age ↔ band.Contains age ∧ fixed.Contains age := by
  constructor
  · intro h
    exact ⟨⟨(le_max_left _ _).trans h.1, h.2.trans (min_le_left _ _)⟩,
      ⟨(le_max_right _ _).trans h.1, h.2.trans (min_le_right _ _)⟩⟩
  · rintro ⟨original, constraint⟩
    exact ⟨max_le original.1 constraint.1, le_min original.2 constraint.2⟩

variable {bins : ℕ}

def intervalMass (age weight : Fin bins → ℚ) (band : AgeBand) : ℚ :=
  ∑ k ∈ Finset.univ.filter (fun k => band.Contains (age k)), weight k

def totalMass (weight : Fin bins → ℚ) : ℚ :=
  ∑ k, weight k

/-- The reference readout dots the Ma grid with the supplied marginal weights. -/
def weightedAgeSum (age weight : Fin bins → ℚ) : ℚ :=
  ∑ k, age k * weight k

/-- The exact mean after normalizing the supplied weights. -/
def posteriorMean (age weight : Fin bins → ℚ) : ℚ :=
  weightedAgeSum age weight / totalMass weight

theorem posteriorMean_of_unit_mass (age weight : Fin bins → ℚ) (unitMass : totalMass weight = 1) :
    posteriorMean age weight = weightedAgeSum age weight := by
  simp [posteriorMean, unitMass]

/-- Bounds on both sums suffice to enclose the normalized mean. The
nonnegative numerator and strictly positive denominator justify the endpoint
choices even when the stored weights do not sum to one. -/
theorem posteriorMean_from_sum_bounds (age weight : Fin bins → ℚ)
    {dotLower dotUpper massLower massUpper : ℚ}
    (dotNonnegative : 0 ≤ dotLower)
    (dotBounds : dotLower ≤ weightedAgeSum age weight ∧ weightedAgeSum age weight ≤ dotUpper)
    (massPositive : 0 < massLower)
    (massBounds : massLower ≤ totalMass weight ∧ totalMass weight ≤ massUpper) :
    dotLower / massUpper ≤ posteriorMean age weight ∧
      posteriorMean age weight ≤ dotUpper / massLower := by
  have dotPositive : 0 ≤ weightedAgeSum age weight := dotNonnegative.trans dotBounds.1
  have totalPositive : 0 < totalMass weight := massPositive.trans_le massBounds.1
  have upperPositive : 0 < massUpper := totalPositive.trans_le massBounds.2
  constructor
  · calc
      dotLower / massUpper ≤ weightedAgeSum age weight / massUpper :=
        div_le_div_of_nonneg_right dotBounds.1 upperPositive.le
      _ ≤ posteriorMean age weight :=
        div_le_div_of_nonneg_left dotPositive totalPositive massBounds.2
  · calc
      posteriorMean age weight ≤ weightedAgeSum age weight / massLower :=
        div_le_div_of_nonneg_left dotPositive massPositive massBounds.1
      _ ≤ dotUpper / massLower :=
        div_le_div_of_nonneg_right dotBounds.2 massPositive.le

/-- A symmetric error bound around the reported value from any closed
enclosure of the exact value. The radius may itself be rounded upwards. -/
theorem abs_error_from_enclosure {reported exactValue lower upper radius : ℚ}
    (bounds : lower ≤ exactValue ∧ exactValue ≤ upper)
    (lowerError : reported - lower ≤ radius) (upperError : upper - reported ≤ radius) :
    |reported - exactValue| ≤ radius := by
  apply abs_le.mpr
  constructor <;> linarith [bounds.1, bounds.2]

/-- Enclosing all selected bins from the ranked set retains their mass. -/
theorem selected_mass_le (age weight : Fin bins → ℚ) (band : AgeBand)
    (selected : Finset (Fin bins)) (nonnegative : ∀ k, 0 ≤ weight k)
    (encloses : ∀ k ∈ selected, band.Contains (age k)) :
    (∑ k ∈ selected, weight k) ≤ intervalMass age weight band := by
  unfold intervalMass
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k member
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, encloses k member⟩
  · intro k _ _
    exact nonnegative k

theorem intervalMass_mono (age weight : Fin bins → ℚ) (inner outer : AgeBand)
    (nonnegative : ∀ k, 0 ≤ weight k)
    (encloses : ∀ t, inner.Contains t → outer.Contains t) :
    intervalMass age weight inner ≤ intervalMass age weight outer :=
  selected_mass_le age weight outer (Finset.univ.filter (fun k => inner.Contains (age k)))
    nonnegative (fun k member => encloses (age k) (Finset.mem_filter.mp member).2)

/-- The reported envelope keeps a nominal lower bound when post-processing
only widens the band. -/
theorem widening_preserves_nominal_mass (age weight : Fin bins → ℚ) (inner outer : AgeBand)
    (nominal : ℚ) (positive : 0 < totalMass weight) (nonnegative : ∀ k, 0 ≤ weight k)
    (younger : outer.younger ≤ inner.younger) (older : inner.older ≤ outer.older)
    (covered : nominal ≤ intervalMass age weight inner / totalMass weight) :
    nominal ≤ intervalMass age weight outer / totalMass weight := by
  apply (le_div_iff₀ positive).mpr
  exact ((le_div_iff₀ positive).mp covered).trans
    (intervalMass_mono age weight inner outer nonnegative
      (fun _ h => ⟨younger.trans h.1, h.2.trans older⟩))

theorem clip_mass_le (age weight : Fin bins → ℚ) (band fixed : AgeBand)
    (nonnegative : ∀ k, 0 ≤ weight k) :
    intervalMass age weight (band.clip fixed) ≤ intervalMass age weight band :=
  intervalMass_mono age weight (band.clip fixed) band nonnegative
    (fun t h => ((band.clip_contains_iff fixed t).mp h).1)

/-- Rounding the mass downward and the nominal threshold upward gives a
sufficient condition for coverage of the supplied marginal. -/
theorem covers_of_enclosures (age weight : Fin bins → ℚ) (band : AgeBand)
    {nominal retainedLower thresholdUpper : ℚ} (positive : 0 < totalMass weight)
    (retainedBound : retainedLower ≤ intervalMass age weight band)
    (thresholdBound : nominal * totalMass weight ≤ thresholdUpper)
    (decision : thresholdUpper ≤ retainedLower) :
    nominal ≤ intervalMass age weight band / totalMass weight := by
  exact (le_div_iff₀ positive).mpr (thresholdBound.trans (decision.trans retainedBound))

/-- Rounding in the other direction gives a sufficient condition that the
final interval falls below nominal mass, including after clipping. -/
theorem below_of_enclosures (age weight : Fin bins → ℚ) (band : AgeBand)
    {nominal retainedUpper thresholdLower : ℚ} (positive : 0 < totalMass weight)
    (retainedBound : intervalMass age weight band ≤ retainedUpper)
    (thresholdBound : thresholdLower ≤ nominal * totalMass weight)
    (decision : retainedUpper < thresholdLower) :
    intervalMass age weight band / totalMass weight < nominal := by
  exact (div_lt_iff₀ positive).mpr ((lt_of_le_of_lt retainedBound decision).trans_le thresholdBound)

/-- Descending mass, with the smaller grid index first on an exact tie. -/
abbrev precedes (weight : Fin bins → ℚ) (i j : Fin bins) : Prop :=
  weight j < weight i ∨ weight i = weight j ∧ i ≤ j

theorem precedes_trans (weight : Fin bins → ℚ) {i j k : Fin bins}
    (ij : precedes weight i j) (jk : precedes weight j k) : precedes weight i k := by
  rcases ij with ij | ⟨eqij, ij⟩ <;> rcases jk with jk | ⟨eqjk, jk⟩
  · exact Or.inl (jk.trans ij)
  · exact Or.inl (by simpa only [← eqjk] using ij)
  · exact Or.inl (by simpa only [← eqij] using jk)
  · exact Or.inr ⟨eqij.trans eqjk, ij.trans jk⟩

theorem precedes_total (weight : Fin bins → ℚ) (i j : Fin bins) :
    precedes weight i j ∨ precedes weight j i := by
  rcases lt_trichotomy (weight i) (weight j) with less | equal | greater
  · exact Or.inr (Or.inl less)
  · rcases le_total i j with ij | ji
    · exact Or.inl (Or.inr ⟨equal, ij⟩)
    · exact Or.inr (Or.inr ⟨equal.symm, ji⟩)
  · exact Or.inl (Or.inl greater)

def rankedBins (weight : Fin bins → ℚ) : List (Fin bins) :=
  (List.finRange bins).mergeSort (fun i j => decide (precedes weight i j))

theorem rankedBins_perm (weight : Fin bins → ℚ) :
    (rankedBins weight).Perm (List.finRange bins) :=
  List.mergeSort_perm _ _

theorem rankedBins_sorted (weight : Fin bins → ℚ) :
    (rankedBins weight).Pairwise (precedes weight) := by
  have comparisonTransitive (i j k : Fin bins)
      (ij : decide (precedes weight i j) = true)
      (jk : decide (precedes weight j k) = true) :
      decide (precedes weight i k) = true :=
    decide_eq_true (precedes_trans weight (of_decide_eq_true ij) (of_decide_eq_true jk))
  have comparisonTotal (i j : Fin bins) :
      (decide (precedes weight i j) || decide (precedes weight j i)) = true := by
    simpa only [Bool.or_eq_true_iff, decide_eq_true_eq] using precedes_total weight i j
  have sorted := List.sorted_mergeSort (le := fun i j => decide (precedes weight i j))
    comparisonTransitive comparisonTotal (List.finRange bins)
  simpa only [rankedBins, decide_eq_true_eq] using sorted

/-- In a strictly increasing Ma grid, a tied pair of distinct bins in rank
order necessarily puts the younger age first. -/
theorem tie_prefers_younger (age weight : Fin bins → ℚ) (increasing : StrictMono age) :
    (rankedBins weight).Pairwise (fun i j => weight i = weight j → i ≠ j → age i < age j) := by
  apply (rankedBins_sorted weight).imp
  intro i j before equal distinct
  rcases before with higher | ⟨_, index⟩
  · exact False.elim ((ne_of_lt higher) equal.symm)
  · exact increasing (lt_of_le_of_ne index distinct)

def prefixMass (weight : Fin bins → ℚ) (ranked : List (Fin bins)) : ℚ :=
  (ranked.map weight).sum

/-- Count the bins up to and including the first crossing. For an infeasible
threshold this consumes the entire list. -/
def selectionCount (weight : Fin bins → ℚ) (threshold : ℚ) : List (Fin bins) → ℕ
  | [] => 0
  | i :: rest =>
    if threshold ≤ weight i then 1 else (selectionCount weight (threshold - weight i) rest).succ

theorem selectionCount_shortest (weight : Fin bins → ℚ) (ranked : List (Fin bins))
    (threshold : ℚ) (positive : 0 < threshold) (feasible : threshold ≤ prefixMass weight ranked) :
    let count := selectionCount weight threshold ranked
    0 < count ∧ count ≤ ranked.length ∧ threshold ≤ prefixMass weight (ranked.take count) ∧
      ∀ k < count, prefixMass weight (ranked.take k) < threshold := by
  induction ranked generalizing threshold with
  | nil => simp [prefixMass] at feasible; exact (not_lt_of_ge feasible positive).elim
  | cons i rest ih =>
    have sumFeasible : threshold ≤ weight i + prefixMass weight rest := feasible
    by_cases crosses : threshold ≤ weight i
    · simp only [selectionCount, if_pos crosses]
      refine ⟨Nat.zero_lt_succ _, Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
      · simpa [prefixMass] using crosses
      · intro k smaller
        have zero : k = 0 := Nat.lt_one_iff.mp smaller
        simpa [zero, prefixMass] using positive
    · have residualPos : 0 < threshold - weight i := sub_pos.mpr (lt_of_not_ge crosses)
      have residualFits : threshold - weight i ≤ prefixMass weight rest := by linarith
      obtain ⟨_, lengthOK, enough, shorter⟩ := ih _ residualPos residualFits
      simp only [selectionCount, if_neg crosses]
      refine ⟨Nat.zero_lt_succ _, Nat.succ_le_succ lengthOK, ?_, ?_⟩
      · change threshold ≤ weight i +
          prefixMass weight (rest.take (selectionCount weight (threshold - weight i) rest))
        linarith
      · intro k smaller
        cases k with
        | zero => simpa [prefixMass] using positive
        | succ k =>
          have lacks := shorter k (Nat.lt_of_succ_lt_succ smaller)
          change weight i + prefixMass weight (rest.take k) < threshold
          linarith

private theorem prefixMass_eq_sum (weight : Fin bins → ℚ) (ranked : List (Fin bins))
    (unique : ranked.Nodup) : prefixMass weight ranked = ∑ k ∈ ranked.toFinset, weight k := by
  induction ranked with
  | nil => simp [prefixMass]
  | cons i rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have absent : i ∉ rest.toFinset := fun h => fresh (List.mem_toFinset.mp h)
    change weight i + prefixMass weight rest = ∑ k ∈ (i :: rest).toFinset, weight k
    rw [List.toFinset_cons, Finset.sum_insert absent, ih tail]

theorem rankedBins_mass (weight : Fin bins → ℚ) : prefixMass weight (rankedBins weight) = totalMass weight := by
  have perm := rankedBins_perm weight
  rw [prefixMass_eq_sum weight _ (perm.nodup_iff.mpr (List.nodup_finRange bins))]
  have allBins : (rankedBins weight).toFinset = Finset.univ := by
    ext k
    simp [perm.mem_iff, List.mem_finRange]
  rw [allBins, totalMass]

def rankedSelection (weight : Fin bins → ℚ) (nominal : ℚ) : List (Fin bins) :=
  let ranked := rankedBins weight
  ranked.take (selectionCount weight (nominal * totalMass weight) ranked)

theorem rankedSelection_spec (weight : Fin bins → ℚ) (nominal : ℚ)
    (nominalPos : 0 < nominal) (nominalOK : nominal ≤ 1) (positive : 0 < totalMass weight) :
    let ranked := rankedBins weight
    let count := selectionCount weight (nominal * totalMass weight) ranked
    0 < count ∧ count ≤ ranked.length ∧ nominal * totalMass weight ≤ prefixMass weight (rankedSelection weight nominal) ∧
      ∀ k < count, prefixMass weight (ranked.take k) < nominal * totalMass weight := by
  apply selectionCount_shortest _ _ _ (mul_pos nominalPos positive)
  calc
    nominal * totalMass weight ≤ 1 * totalMass weight :=
      mul_le_mul_of_nonneg_right nominalOK positive.le
    _ = prefixMass weight (rankedBins weight) := by rw [one_mul, rankedBins_mass]

/-- Take the closed hull of the selected grid points and the stated mean. -/
def rawBand (age : Fin bins → ℚ) (mean : ℚ) : List (Fin bins) → AgeBand
  | [] => ⟨mean, mean⟩
  | i :: rest =>
    let tail := rawBand age mean rest
    ⟨min (age i) tail.younger, max (age i) tail.older⟩

theorem rawBand_contains (age : Fin bins → ℚ) (mean : ℚ) (selected : List (Fin bins)) :
    (rawBand age mean selected).Contains mean ∧
      ∀ k ∈ selected, (rawBand age mean selected).Contains (age k) := by
  induction selected with
  | nil => simp [rawBand, AgeBand.Contains]
  | cons i rest ih =>
    have widens (t : ℚ) (h : (rawBand age mean rest).Contains t) :
        (rawBand age mean (i :: rest)).Contains t :=
      ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
    refine ⟨widens mean ih.1, ?_⟩
    intro k member
    rcases List.mem_cons.mp member with rfl | used
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact widens _ (ih.2 k used)

theorem rawBand_meets_nominal (age weight : Fin bins → ℚ) (mean nominal : ℚ)
    (nominalPos : 0 < nominal) (nominalOK : nominal ≤ 1) (positive : 0 < totalMass weight)
    (nonnegative : ∀ k, 0 ≤ weight k) :
    nominal ≤ intervalMass age weight (rawBand age mean (rankedSelection weight nominal)) / totalMass weight := by
  have unique : (rankedSelection weight nominal).Nodup :=
    List.Nodup.sublist (List.take_sublist _ _)
      ((rankedBins_perm weight).nodup_iff.mpr (List.nodup_finRange bins))
  have enough := (rankedSelection_spec weight nominal nominalPos nominalOK positive).2.2.1
  rw [prefixMass_eq_sum weight _ unique] at enough
  apply (le_div_iff₀ positive).mpr
  exact enough.trans (selected_mass_le age weight _ _ nonnegative
    (fun k h => (rawBand_contains age mean _).2 k (List.mem_toFinset.mp h)))

def youngerBound (current : ℚ) : List AgeBand → ℚ
  | [] => current
  | band :: earlier => min current (youngerBound band.younger earlier)

def olderBound (current : ℚ) : List AgeBand → ℚ
  | [] => current
  | band :: later => max current (olderBound band.older later)

/-- Earlier bands are supplied nearest first in base-to-top order reversed.
The younger endpoint uses the prefix minimum and the older endpoint the
suffix maximum in the original base-to-top sequence. -/
def orderedBand (earlier : List AgeBand) (current : AgeBand) (later : List AgeBand) : AgeBand :=
  ⟨youngerBound current.younger earlier, olderBound current.older later⟩

theorem orderedBand_widens (earlier : List AgeBand) (current : AgeBand) (later : List AgeBand) :
    (orderedBand earlier current later).younger ≤ current.younger ∧
    current.older ≤ (orderedBand earlier current later).older := by
  constructor
  · cases earlier with
    | nil => exact le_rfl
    | cons _ _ => exact min_le_left _ _
  · cases later with
    | nil => exact le_rfl
    | cons _ _ => exact le_max_left _ _

abbrev OrderedPair (lower upper : AgeBand) : Prop :=
  upper.younger ≤ lower.younger ∧ upper.older ≤ lower.older

theorem orderedBand_step (earlier : List AgeBand) (lower upper : AgeBand) (later : List AgeBand) :
    OrderedPair (orderedBand earlier lower (upper :: later)) (orderedBand (lower :: earlier) upper later) :=
  ⟨min_le_right _ _, le_max_right _ _⟩

def sectionOrdered : List AgeBand → Bool
  | lower :: upper :: tail => decide (OrderedPair lower upper) && sectionOrdered (upper :: tail)
  | _ => true

theorem sectionOrdered_pairwise (bands : List AgeBand) (ordered : sectionOrdered bands = true) :
    bands.Pairwise OrderedPair := by
  induction bands with
  | nil => simp
  | cons lower rest ih =>
    cases rest with
    | nil => simp
    | cons upper tail =>
      change (decide (OrderedPair lower upper) && sectionOrdered (upper :: tail)) = true at ordered
      obtain ⟨step, steps⟩ := Bool.and_eq_true_iff.mp ordered
      have adjacent : OrderedPair lower upper := of_decide_eq_true step
      have other := ih steps
      refine List.pairwise_cons.mpr ⟨?_, other⟩
      intro band member
      rcases List.mem_cons.mp member with rfl | later
      · exact adjacent
      · have after := (List.pairwise_cons.mp other).1 band later
        exact ⟨after.1.trans adjacent.1, after.2.trans adjacent.2⟩

def widenFrom (earlier : List AgeBand) : List AgeBand → List AgeBand
  | [] => []
  | current :: later => orderedBand earlier current later :: widenFrom (current :: earlier) later

def widenSection (bands : List AgeBand) : List AgeBand := widenFrom [] bands

theorem widenFrom_ordered (earlier raw : List AgeBand) :
    sectionOrdered (widenFrom earlier raw) = true := by
  induction raw generalizing earlier with
  | nil => rfl
  | cons lower later ih =>
    cases later with
    | nil => rfl
    | cons upper tail =>
      change (decide (OrderedPair (orderedBand earlier lower (upper :: tail))
        (orderedBand (lower :: earlier) upper tail)) &&
        sectionOrdered (widenFrom (lower :: earlier) (upper :: tail))) = true
      simp [orderedBand_step, ih (lower :: earlier)]

theorem widenSection_ordered (raw : List AgeBand) : sectionOrdered (widenSection raw) = true :=
  widenFrom_ordered [] raw

theorem orderedBand_meets_nominal (age weight : Fin bins → ℚ) (mean nominal : ℚ)
    (earlier later : List AgeBand) (nominalPos : 0 < nominal) (nominalOK : nominal ≤ 1)
    (positive : 0 < totalMass weight) (nonnegative : ∀ k, 0 ≤ weight k) :
    let raw := rawBand age mean (rankedSelection weight nominal)
    nominal ≤ intervalMass age weight (orderedBand earlier raw later) / totalMass weight := by
  dsimp only
  have wide := orderedBand_widens earlier (rawBand age mean (rankedSelection weight nominal)) later
  exact widening_preserves_nominal_mass age weight _ _ nominal positive nonnegative wide.1 wide.2
    (rawBand_meets_nominal age weight mean nominal nominalPos nominalOK positive nonnegative)

#print axioms rankedBins_perm
#print axioms rankedBins_sorted
#print axioms tie_prefers_younger
#print axioms rankedSelection_spec
#print axioms sectionOrdered_pairwise
#print axioms widenSection_ordered
#print axioms orderedBand_meets_nominal
#print axioms posteriorMean_of_unit_mass
#print axioms posteriorMean_from_sum_bounds
#print axioms abs_error_from_enclosure

end GeoLean.OneStrata.R01.IntervalReadout
