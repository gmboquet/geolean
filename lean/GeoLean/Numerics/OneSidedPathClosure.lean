import Mathlib

/-!
# Closure of oriented one-sided path balances

Each edge of the path represents one local inequality and its two signed
face values. Bounds on different sides of an omitted edge do not impose a
joint constraint. This development uses finite available anchors and exact
local intervals. It describes feasible paths under the supplied inequalities.
-/

namespace GeoLean.Numerics.OneSidedPathClosure

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The local increment plus outward transport is nonpositive. -/
def Admissible (localValue left right : K) : Prop :=
  localValue + right - left ≤ 0

/-- Existence over a closed local interval is equivalent to using its lower endpoint. -/
theorem admissible_local_interval_iff {lo hi left right : K} (ordered : lo ≤ hi) :
    (∃ d : K, lo ≤ d ∧ d ≤ hi ∧ Admissible d left right) ↔
      Admissible lo left right := by
  constructor
  · rintro ⟨d, hlo, _, hd⟩
    unfold Admissible at hd ⊢
    linarith
  · intro hlo
    exact ⟨lo, le_rfl, ordered, hlo⟩

/-- The attainable upstream maximum gives the exact outgoing upper bound. -/
theorem successor_projection {leftLo leftHi localLo localHi right : K}
    (leftOrdered : leftLo ≤ leftHi) (localOrdered : localLo ≤ localHi) :
    (∃ left d : K, leftLo ≤ left ∧ left ≤ leftHi ∧ localLo ≤ d ∧ d ≤ localHi ∧
      Admissible d left right) ↔ right ≤ leftHi - localLo := by
  constructor
  · rintro ⟨left, d, _, upper, lower, step⟩
    unfold Admissible at step
    linarith
  · intro reaches
    refine ⟨leftHi, localLo, leftOrdered, le_rfl, le_rfl, localOrdered, ?_⟩
    unfold Admissible
    linarith

/-- The attainable downstream minimum gives the exact incoming lower bound. -/
theorem predecessor_projection {rightLo rightHi localLo localHi left : K}
    (rightOrdered : rightLo ≤ rightHi) (localOrdered : localLo ≤ localHi) :
    (∃ right d : K, rightLo ≤ right ∧ right ≤ rightHi ∧ localLo ≤ d ∧ d ≤ localHi ∧
      Admissible d left right) ↔ rightLo + localLo ≤ left := by
  constructor
  · rintro ⟨right, d, lower, _, localLower, step⟩
    unfold Admissible at step
    linarith
  · intro reaches
    refine ⟨rightLo, localLo, le_rfl, rightOrdered, le_rfl, localOrdered, ?_⟩
    unfold Admissible
    linarith

/-- Sum the admitted local lower operands over an unbroken run of steps. -/
def lowerSum (localLo : ℕ → K) (first : ℕ) : ℕ → K
  | 0 => 0
  | n + 1 => lowerSum localLo first n + localLo (first + n)

/-- On a supported run the intermediate face values cancel. -/
theorem span_bound (face localLo : ℕ → K) (first length : ℕ)
    (steps : ∀ i < length, Admissible (localLo (first + i))
      (face (first + i)) (face (first + i + 1))) :
    lowerSum localLo first length + face (first + length) ≤ face first := by
  induction length with
  | zero => simp [lowerSum]
  | succ n ih =>
      have prefixBound := ih (fun i hi => steps i (Nat.lt_trans hi (Nat.lt_succ_self n)))
      have tail := steps n (Nat.lt_succ_self n)
      unfold Admissible at tail
      rw [lowerSum, Nat.add_succ]
      linarith only [prefixBound, tail]

/-- One available left upper anchor and one available right lower anchor
give an exact feasibility condition for a run with no other face bounds. -/
theorem finite_anchor_compatibility (localLo : ℕ → K) (first length : ℕ) (upper lower : K) :
    (∃ face : ℕ → K, face first ≤ upper ∧ lower ≤ face (first + length) ∧
      ∀ i < length, Admissible (localLo (first + i)) (face (first + i)) (face (first + i + 1))) ↔
      lowerSum localLo first length + lower ≤ upper := by
  constructor
  · rintro ⟨face, left, right, steps⟩
    have total := span_bound face localLo first length steps
    linarith
  · intro compatible
    let trace : ℕ → K := fun i => upper - lowerSum localLo first i
    have atStart : trace 0 ≤ upper := by simp [trace, lowerSum]
    have atEnd : lower ≤ trace length := by
      dsimp [trace]
      linarith
    have advance (i : ℕ) : Admissible (localLo (first + i)) (trace i) (trace (i + 1)) := by
      simp [Admissible, trace, lowerSum] <;> linarith
    refine ⟨fun faceIndex => trace (faceIndex - first), ?_, ?_, ?_⟩
    · change trace (first - first) ≤ upper
      simpa using atStart
    · change lower ≤ trace (first + length - first)
      have lastIndex : first + length - first = length := by omega
      rw [lastIndex]
      exact atEnd
    · intro i _
      change Admissible (localLo (first + i)) (trace (first + i - first)) (trace (first + i + 1 - first))
      have leftIndex : first + i - first = i := by omega
      have rightIndex : first + i + 1 - first = i + 1 := by omega
      rw [leftIndex, rightIndex]
      exact advance i

/-- Independently attainable prefix and suffix endpoints give the sharp
cap on the local interval when joined by the one middle inequality. -/
theorem local_cap_iff {prefixSet suffixSet : K → Prop} {upper lower lo hi d : K}
    (prefixBound : ∀ x, prefixSet x → x ≤ upper) (suffixBound : ∀ y, suffixSet y → lower ≤ y)
    (prefixAttained : prefixSet upper) (suffixAttained : suffixSet lower) :
    (∃ x y : K, prefixSet x ∧ suffixSet y ∧ lo ≤ d ∧ d ≤ hi ∧ Admissible d x y) ↔
      lo ≤ d ∧ d ≤ min hi (upper - lower) := by
  constructor
  · rintro ⟨x, y, px, sy, plo, phi, step⟩
    have hx := prefixBound x px
    have hy := suffixBound y sy
    unfold Admissible at step
    exact ⟨plo, le_min phi (by linarith)⟩
  · rintro ⟨plo, cap⟩
    refine ⟨upper, lower, prefixAttained, suffixAttained, plo, le_trans cap (min_le_left _ _), ?_⟩
    have hd : d ≤ upper - lower := le_trans cap (min_le_right _ _)
    unfold Admissible
    linarith

/-- Retain both sides of a prefix/suffix splice when their adjacent
endpoints satisfy the single intervening step. -/
theorem splice_adjacent {V : Type*} {p q : ℕ → V} {k : ℕ}
    {state : ℕ → V → Prop} {step : ℕ → V → V → Prop}
    (prefixStates : ∀ i, i ≤ k → state i (p i))
    (suffixStates : ∀ i, k < i → state i (q i))
    (prefixSteps : ∀ i, i < k → step i (p i) (p (i + 1)))
    (suffixSteps : ∀ i, k < i → step i (q i) (q (i + 1)))
    (bridge : step k (p k) (q (k + 1))) :
    ∃ r : ℕ → V, (∀ i, state i (r i)) ∧ (∀ i, step i (r i) (r (i + 1))) ∧
      (∀ i ≤ k, r i = p i) ∧ (∀ i, k < i → r i = q i) := by
  let r : ℕ → V := fun i => if i ≤ k then p i else q i
  have leftEq (i : ℕ) (hi : i ≤ k) : r i = p i := if_pos hi
  have rightEq (i : ℕ) (hi : k < i) : r i = q i := if_neg (not_le_of_gt hi)
  refine ⟨r, ?_, ?_, leftEq, rightEq⟩
  · intro i
    by_cases hi : i ≤ k
    · rw [leftEq i hi]
      exact prefixStates i hi
    · have hk : k < i := lt_of_not_ge hi
      rw [rightEq i hk]
      exact suffixStates i hk
  · intro i
    rcases lt_trichotomy i k with earlier | equal | later
    · rw [leftEq i (le_of_lt earlier), leftEq (i + 1) (Nat.succ_le_of_lt earlier)]
      exact prefixSteps i earlier
    · subst i
      rw [leftEq k le_rfl, rightEq (k + 1) (Nat.lt_succ_self k)]
      exact bridge
    · rw [rightEq i later, rightEq (i + 1) (later.trans (Nat.lt_succ_self i))]
      exact suffixSteps i later

end GeoLean.Numerics.OneSidedPathClosure
