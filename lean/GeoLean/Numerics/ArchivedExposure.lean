import Mathlib.Tactic

/-! Conditional archive rules. No assertion of provenance or readiness. -/
namespace GeoLean.Numerics.ArchivedExposure

theorem delay_subset {atTime small large : ℚ} (h : small ≤ large)
    (eligible : atTime+large ≤ 0) : atTime+small ≤ 0 := by linarith

/-- An archive with earlier availability can still produce a worse
score, so evidence inclusion does not imply monotone performance. -/
theorem score_reversal :
    ((1:ℚ)-9/10)^2 < (1-1/5)^2 ∧ (1/5:ℚ)^2 < (9/10:ℚ)^2 := by norm_num

theorem balance {m n a b c d gain ext₁ ext₂ : ℚ}
    (upper : m*c = m*a+ext₁-gain)
    (lower : n*d = n*b+ext₂+gain) :
    m*c+n*d = m*a+n*b+ext₁+ext₂ := by linarith

theorem mixture {l u a b x y p q : ℚ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : l ≤ x ∧ x ≤ u) (hy : a ≤ y ∧ y ≤ b) :
    p*l+q*a ≤ p*x+q*y ∧ p*x+q*y ≤ p*u+q*b := by
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left hx.1 hp)
                    (mul_le_mul_of_nonneg_left hy.1 hq),
         add_le_add (mul_le_mul_of_nonneg_left hx.2 hp)
                    (mul_le_mul_of_nonneg_left hy.2 hq)⟩

def brier (q f : ℚ) := f*(1-q)^2+(1-f)*q^2

theorem loss_gap (q f : ℚ) : brier q f - brier f f = (q-f)^2 := by
  unfold brier
  ring

theorem upper_loss {l u q f : ℚ} (a : l ≤ q) (b : q ≤ u) :
    brier q f ≤ max (brier l f) (brier u f) := by
  rcases le_total q f with h | h
  · apply le_trans _ (le_max_left _ _)
    unfold brier
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ 2*f-l-q by linarith)]
  · apply le_trans _ (le_max_right _ _)
    unfold brier
    nlinarith [mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ u+q-2*f by linarith)]

end GeoLean.Numerics.ArchivedExposure
