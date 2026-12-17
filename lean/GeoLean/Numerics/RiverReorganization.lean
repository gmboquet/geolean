import Mathlib.Tactic

/-! A scalar is an SI magnitude for one conserved quantity on one slab.
Apply to volume and each declared dry-mass class separately. -/
namespace GeoLean.Numerics.RiverReorganization

theorem ledger (u m s incoming transferred share released outgoing : ℚ) :
    let bypass := transferred * share
    let middle := transferred - bypass
    (u + incoming - transferred) + (m + middle - released) +
      (s + bypass + released - outgoing) + outgoing = u+m+s+incoming := by
  dsimp
  ring

theorem retention {stock inputAmount alpha : ℚ} (h : 0 ≤ stock) (i : 0 ≤ inputAmount)
    (a : 0 ≤ alpha) (b : alpha ≤ 1) :
    0 ≤ (stock+inputAmount)*alpha ∧ 0 ≤ stock+inputAmount-(stock+inputAmount)*alpha := by
  have x := add_nonneg h i
  exact ⟨mul_nonneg x a, sub_nonneg.mpr (mul_le_of_le_one_right x b)⟩

theorem distinguish_release (opening via fraction : ℚ) :
    (opening + via - opening*fraction)*fraction =
    (opening-opening*fraction)*fraction + via*fraction := by ring

/-- A pulse at the inlet with no initial stock, complete pass and
release, and no later supply. One bin of travel via the middle. -/
theorem pulse (x fraction : ℚ) :
    x*fraction + (x-x*fraction) = x := by ring

theorem first_error {x a b : ℚ} (hx : 0 ≤ x) (hab : a ≤ b) :
    |x*b-x*a| = x*(b-a) := by
  rw [← mul_sub, abs_of_nonneg (mul_nonneg hx (sub_nonneg.mpr hab))]

theorem indistinguishable_labels :
    (6/10:ℚ)*0 + (3/10)*1 + (1/10)*2 = (1/2)*0 + (1/2)*1 + 0*2 ∧
    (0:ℚ) < 8/100 ∧ (8/100:ℚ) < 1/10 := by norm_num

/-- Even a classifier with equal symmetric loss can reverse on a
different endpoint of the dating interval. -/
theorem censored_score (norm p q : ℚ) :
    (norm-2*p)-(norm-2*q) = 2*(q-p) := by ring

end GeoLean.Numerics.RiverReorganization
