import Mathlib.Tactic

/-!
Conditional observations for a single occupied opportunity. Variables
refer to probabilities, with no assumed conversion from empirical counts
to exact chances. The geological time axis here runs forward.
-/
namespace GeoLean.Historical.FossilDetection

def seen (occupancy preservation effort reference : ℚ) : ℚ :=
  occupancy * (preservation * (effort / (effort + reference)))

/-- Scaling the preservation probability by occupancy while setting
occupancy to one can reproduce the same observation exactly. -/
theorem observation_equivalence (x p e r : ℚ) :
    seen x p e r = seen 1 (x * p) e r := by
  unfold seen
  ring

theorem two_traits :
    seen (1/4) (3/5) 2 1 = seen 1 (3/10) (1/2) 1 ∧
    seen (1/2) (3/5) 2 1 = seen 1 (3/5) (1/2) 1 := by
  norm_num [seen]

/-- A nonzero lower bound on detection limits how large an occupancy
could have been, given an upper bound on the true occurrence rate. -/
theorem occupancy_upper {x d low hi : ℚ} (hx : 0 ≤ x)
    (hd : 0 < low) (det : low ≤ d) (observed : x * d ≤ hi) :
    x ≤ hi / low :=
  (le_div_iff₀ hd).2 ((mul_le_mul_of_nonneg_left det hx).trans observed)

theorem occupancy_lower {x d high lo : ℚ} (hx : 0 ≤ x)
    (hd : 0 < high) (det : d ≤ high) (observed : lo ≤ x * d) :
    lo / high ≤ x :=
  (div_le_iff₀ hd).2 (observed.trans (mul_le_mul_of_nonneg_left det hx))

/-- Sufficient for a strict occupancy difference. One must separately
justify matched pre-crisis denominators to call it selective loss. -/
theorem selective {x y dx dy minX maxY upperX lowerY : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (px : 0 < minX) (py : 0 < maxY)
    (dxlo : minX ≤ dx) (dyhi : dy ≤ maxY)
    (a : x * dx ≤ upperX) (b : lowerY ≤ y * dy)
    (gap : upperX * maxY < lowerY * minX) : x < y := by
  have h := (div_lt_div_iff₀ px py).2 gap
  exact lt_of_le_of_lt (occupancy_upper hx px dxlo a)
    (lt_of_lt_of_le h (occupancy_lower hy py dyhi b))

/-- Conversely no decline is necessary if every observed frequency
itself lies in the allowed detection band for that trait. This result
uses independent bands and cannot remove shared survey constraints. -/
theorem no_decline {r lower upper : ℚ} (lo : lower ≤ r) (hi : r ≤ upper) :
    ∃ d : ℚ, lower ≤ d ∧ d ≤ upper ∧ (1 : ℚ) * d = r :=
  ⟨r, lo, hi, one_mul _⟩

/-- Equal additive calibration offsets do not change the regional lag.
Over a rectangular local-error set, strict ordering requires a gap
larger than the sum of the two radii. Equality permits a tie. -/
theorem strict_order_iff {west east common a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∀ u v : ℚ, |u| ≤ a → |v| ≤ b →
      west + common + u < east + common + v) ↔ a + b < east - west := by
  constructor
  · intro all
    have h := all a (-b) (by simp [abs_of_nonneg ha]) (by simp [abs_of_nonneg hb])
    linarith
  · intro h u v hu hv
    linarith [(abs_le.mp hu).2, (abs_le.mp hv).1]

end GeoLean.Historical.FossilDetection
