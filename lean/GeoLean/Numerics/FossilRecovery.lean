import Mathlib.Tactic

/-! An exchangeable two-bin fossil survey, conditional on supplied
opportunity probabilities. This model does not identify historical truth. -/
namespace GeoLean.Numerics.FossilRecovery

def observed (early late a preserved search : ℚ) :=
  (a * early + (1-a) * late) * preserved * search

/-- Changing the retained proportion with age can hide entirely
different historical trajectories, even with fixed collection effort. -/
theorem counts_coincide (a : ℚ) :
    observed (2/5) (1/5) a 1 (1/2) =
    observed (4/5) (4/5) a ((1+a)/2) (1/4) := by
  unfold observed
  ring

/-- At three times the original search effort, the earlier
equality fails. A prospectively reserved comparison is needed. -/
theorem increased_effort {a : ℚ} (h : 0 ≤ a) :
    observed (2/5) (1/5) a 1 (3/4) <
    observed (4/5) (4/5) a ((1+a)/2) (1/2) := by
  unfold observed
  linarith

theorem same_update {p q evidence : ℚ} (h : evidence ≠ 0) (s : p+q = 1) :
    p*evidence/(p*evidence+q*evidence) = p := by
  rw [← add_mul, s, one_mul]
  exact mul_div_cancel_right₀ p h

theorem local_balance (n early late joint : ℚ) :
    n*late - n*early = n*(late-joint) - n*(early-joint) := by ring

theorem repeated_view {loss : ℚ} : (loss+loss)/2 = loss := by ring

theorem lag_range {r k : ℚ} (a : 0 ≤ r) (b : r < 1) (c : 0 ≤ k) :
    0 ≤ r*k/(1-r+r*k) ∧ r*k/(1-r+r*k) ≤ 1 := by
  have x := mul_nonneg a c
  have y : 0 < 1-r+r*k := by linarith
  exact ⟨div_nonneg x y.le, (div_le_iff₀ y).mpr (by linarith)⟩

end GeoLean.Numerics.FossilRecovery
