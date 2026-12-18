import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fin.Basic

/-! Exact first inclusive sampled attainment in a rectangular image with one threshold. -/

namespace GeoLean.Numerics.RectangularFirstSample

structure Band (K : Type*) [LE K] where
  lower : K
  upper : K
  ordered : lower ≤ upper

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Missing cells leave the rectangular witness value unrestricted. -/
def Admits : Option (Band K) → K → Prop
  | none, _ => True
  | some band, value => band.lower ≤ value ∧ value ≤ band.upper

def KnownLowerLt : Option (Band K) → K → Prop
  | none, _ => True
  | some band, threshold => band.lower < threshold

def latestThreshold (thresholdHi : K) : Option (Band K) → K
  | none => thresholdHi
  | some band => min thresholdHi band.upper

/-- One step of the running earlier-maximum scan used by the projector. -/
def pushKnownLower (previous : Option K) : Option (Band K) → Option K
  | none => previous
  | some band => some (match previous with
    | none => band.lower
    | some lower => max lower band.lower)

def AboveOptionalLower (threshold : K) : Option K → Prop
  | none => True
  | some lower => lower < threshold

theorem above_pushKnownLower_iff (threshold : K) (previous : Option K) (cell : Option (Band K)) :
    AboveOptionalLower threshold (pushKnownLower previous cell) ↔
      AboveOptionalLower threshold previous ∧ KnownLowerLt cell threshold := by
  cases previous <;> cases cell <;>
    simp [AboveOptionalLower, pushKnownLower, KnownLowerLt, max_lt_iff]

/-- The largest threshold consistent with the threshold band cap and an inclusive hit. -/
theorem threshold_le_latest_iff (threshold thresholdHi : K) (cell : Option (Band K)) :
    threshold ≤ latestThreshold thresholdHi cell ↔
      threshold ≤ thresholdHi ∧ ∃ value, Admits cell value ∧ threshold ≤ value := by
  cases cell with
  | none =>
    constructor
    · intro capped
      exact ⟨capped, threshold, True.intro, le_rfl⟩
    · intro hit
      exact hit.1
  | some band =>
    constructor
    · intro capped
      exact ⟨capped.trans (min_le_left _ _), band.upper, ⟨band.ordered, le_rfl⟩,
        capped.trans (min_le_right _ _)⟩
    · rintro ⟨capped, value, ⟨_, upper⟩, hit⟩
      exact le_min capped (hit.trans upper)

private def lowChoice (threshold : K) : Option (Band K) → K
  | none => threshold - 1
  | some band => band.lower

private theorem lowChoice_admits (threshold : K) (cell : Option (Band K)) :
    Admits cell (lowChoice threshold cell) := by
  cases cell with
  | none => exact True.intro
  | some band => exact ⟨le_rfl, band.ordered⟩

private theorem lowChoice_lt (threshold : K) (cell : Option (Band K))
    (known : KnownLowerLt cell threshold) : lowChoice threshold cell < threshold := by
  cases cell with
  | none => exact sub_lt_self _ zero_lt_one
  | some band => exact known

private theorem knownLowerLt_of_value_lt {cell : Option (Band K)} {value threshold : K}
    (admitted : Admits cell value) (strict : value < threshold) : KnownLowerLt cell threshold := by
  cases cell with
  | none => exact True.intro
  | some band => exact admitted.1.trans_lt strict

/-- A rectangular witness with a shared threshold, strict earlier misses and one inclusive hit. -/
def FirstPossible {n : ℕ} (cells : Fin n → Option (Band K))
    (thresholdLo thresholdHi : K) (query : Fin n) : Prop :=
  ∃ (threshold : K) (values : Fin n → K), thresholdLo ≤ threshold ∧ threshold ≤ thresholdHi ∧
    (∀ i, Admits (cells i) (values i)) ∧ (∀ i < query, values i < threshold) ∧ threshold ≤ values query

theorem firstPossible_iff {n : ℕ} (cells : Fin n → Option (Band K))
    (thresholdLo thresholdHi : K) (query : Fin n) :
    FirstPossible cells thresholdLo thresholdHi query ↔
      thresholdLo ≤ latestThreshold thresholdHi (cells query) ∧
      ∀ i < query, KnownLowerLt (cells i) (latestThreshold thresholdHi (cells query)) := by
  let latest := latestThreshold thresholdHi (cells query)
  constructor
  · rintro ⟨threshold, values, floor, cap, admitted, earlier, hit⟩
    have latest_bound : threshold ≤ latest :=
      (threshold_le_latest_iff threshold thresholdHi (cells query)).2
        ⟨cap, values query, admitted query, hit⟩
    exact ⟨floor.trans latest_bound, fun i before =>
      knownLowerLt_of_value_lt (admitted i) ((earlier i before).trans_le latest_bound)⟩
  · rintro ⟨floor, earlier⟩
    have self_bound : latest ≤ latestThreshold thresholdHi (cells query) := le_rfl
    obtain ⟨cap, high, high_admits, hits⟩ :=
      (threshold_le_latest_iff latest thresholdHi (cells query)).1 self_bound
    let values : Fin n → K := fun i => if i = query then high else lowChoice latest (cells i)
    refine ⟨latest, values, floor, cap, ?_, ?_, ?_⟩
    · intro i
      by_cases same : i = query
      · subst i
        simpa only [values, if_pos rfl] using high_admits
      · simpa only [values, if_neg same] using lowChoice_admits latest (cells i)
    · intro i before
      simpa only [values, if_neg (Fin.ne_of_lt before)] using
        lowChoice_lt latest (cells i) (earlier i before)
    · simpa only [values, if_pos rfl] using hits

/-- One shared threshold can strictly exceed every chosen rectangular sample. -/
def NonattainmentPossible {n : ℕ} (cells : Fin n → Option (Band K))
    (thresholdLo thresholdHi : K) : Prop :=
  ∃ (threshold : K) (values : Fin n → K), thresholdLo ≤ threshold ∧ threshold ≤ thresholdHi ∧
    (∀ i, Admits (cells i) (values i)) ∧ ∀ i, values i < threshold

theorem nonattainmentPossible_iff {n : ℕ} (cells : Fin n → Option (Band K))
    {thresholdLo thresholdHi : K} (ordered : thresholdLo ≤ thresholdHi) :
    NonattainmentPossible cells thresholdLo thresholdHi ↔ ∀ i, KnownLowerLt (cells i) thresholdHi := by
  constructor
  · rintro ⟨threshold, values, _, cap, admitted, missed⟩ i
    exact knownLowerLt_of_value_lt (admitted i) ((missed i).trans_le cap)
  · intro earlier
    exact ⟨thresholdHi, fun i => lowChoice thresholdHi (cells i), ordered, le_rfl,
      fun i => lowChoice_admits thresholdHi (cells i),
      fun i => lowChoice_lt thresholdHi (cells i) (earlier i)⟩

end GeoLean.Numerics.RectangularFirstSample
