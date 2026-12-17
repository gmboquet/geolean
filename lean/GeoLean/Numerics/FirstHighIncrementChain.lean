import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Interval propagation and endpoint compatibility for sampled first-high evidence. -/

namespace GeoLean.Numerics.FirstHighIncrementChain

/-- Adding a closed increment to a nonempty half-open reachable interval preserves the open bound. -/
theorem extend_open {lo hi dLo dHi y : ℝ} (hne : lo < hi) (hd : dLo ≤ dHi) :
    (∃ x : ℝ, lo ≤ x ∧ x < hi ∧ dLo ≤ y - x ∧ y - x ≤ dHi) ↔
      lo + dLo ≤ y ∧ y < hi + dHi := by
  constructor
  · rintro ⟨x, hxlo, hxhi, hxdlo, hxdhi⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨max lo (y - dHi), le_max_left _ _, max_lt hne (by linarith), ?_, ?_⟩
    · have h : max lo (y - dHi) ≤ y - dLo := max_le (by linarith) (by linarith)
      linarith
    · have h := le_max_right lo (y - dHi)
      linarith

/-- A low prefix and a feasible suffix through the same sample value give a feasible full path. -/
theorem splice {p q : ℕ → ℝ} {k : ℕ} (hEq : p k = q k)
    {state : ℕ → ℝ → Prop} {step : ℕ → ℝ → ℝ → Prop}
    (hp : ∀ i, i ≤ k → state i (p i)) (hq : ∀ i, k ≤ i → state i (q i))
    (hpStep : ∀ i, i < k → step i (p i) (p (i + 1)))
    (hqStep : ∀ i, k ≤ i → step i (q i) (q (i + 1))) :
    ∃ r : ℕ → ℝ, (∀ i, state i (r i)) ∧ (∀ i, step i (r i) (r (i + 1))) ∧
      (∀ i, i ≤ k → r i = p i) ∧ (∀ i, k ≤ i → r i = q i) := by
  let r : ℕ → ℝ := fun i => if i ≤ k then p i else q i
  have hpEq (i : ℕ) (h : i ≤ k) : r i = p i := if_pos h
  have hqEq (i : ℕ) (h : k ≤ i) : r i = q i := by
    by_cases hi : i ≤ k
    · have he : i = k := Nat.le_antisymm hi h
      subst i
      exact (hpEq k (Nat.le_refl k)).trans hEq
    · exact if_neg hi
  refine ⟨r, ?_, ?_, hpEq, hqEq⟩
  · intro i
    by_cases hi : i ≤ k
    · rw [hpEq i hi]
      exact hp i hi
    · have hk : k ≤ i := le_of_lt (lt_of_not_ge hi)
      rw [hqEq i hk]
      exact hq i hk
  · intro i
    by_cases hi : i < k
    · rw [hpEq i (le_of_lt hi), hpEq (i + 1) (Nat.succ_le_of_lt hi)]
      exact hpStep i hi
    · have hk : k ≤ i := le_of_not_gt hi
      rw [hqEq i hk, hqEq (i + 1) (hk.trans (Nat.le_succ i))]
      exact hqStep i hk

/-- Differencing signed observation corrections only requires their separate endpoint bounds. -/
theorem corrected_increment {p q ea eb dLo dHi aLo aHi bLo bHi : ℝ}
    (hq : dLo ≤ q - p ∧ q - p ≤ dHi)
    (ha : aLo ≤ ea ∧ ea ≤ aHi) (hb : bLo ≤ eb ∧ eb ≤ bHi) :
    dLo + (bLo - aHi) ≤ (q + eb) - (p + ea) ∧
      (q + eb) - (p + ea) ≤ dHi + (bHi - aLo) := by
  rcases hq with ⟨hql, hqu⟩
  rcases ha with ⟨hal, hau⟩
  rcases hb with ⟨hbl, hbu⟩
  exact ⟨by linarith, by linarith⟩

end GeoLean.Numerics.FirstHighIncrementChain
