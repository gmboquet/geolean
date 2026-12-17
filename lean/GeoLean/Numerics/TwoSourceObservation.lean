import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
A single linear measurement of two nonnegative rates. A positive signal
can identify the need for a visible source without placing any finite
upper limit on a second, invisible one. All rates share a mass basis.
-/
namespace GeoLean.Numerics.TwoSourceObservation

def response (x y a b : ℚ) : ℚ := x*a + y*b

theorem lowerBound {x y a b strongest low : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < strongest)
    (ha : a ≤ strongest) (hb : b ≤ strongest)
    (hobs : low ≤ response x y a b) :
    max 0 low / strongest ≤ x+y := by
  apply (div_le_iff₀ hp).mpr
  refine max_le (mul_nonneg (add_nonneg hx hy) hp.le) (hobs.trans ?_)
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hx) (mul_le_mul_of_nonneg_left hb hy)

theorem upperBound {x y a b weakest high : ℚ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hp : 0 < weakest)
    (ha : weakest ≤ a) (hb : weakest ≤ b)
    (hobs : response x y a b ≤ high) :
    x+y ≤ high / weakest := by
  apply (le_div_iff₀ hp).mpr
  apply le_trans _ hobs
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ha hx) (mul_le_mul_of_nonneg_left hb hy)

theorem firstNecessary {x y a : ℚ} (ha : 0 < a)
    (signal : 0 < response x y a 0) : 0 < x := by
  simp only [response, mul_zero, add_zero] at signal
  exact pos_of_mul_pos_left signal ha.le

/-- Even a detected interval with an exactly known first rate admits
arbitrarily large integrated mass if the second coefficient can vanish. -/
theorem invisible {x a dt bound : ℚ}
    (hx : 0 ≤ x) (ht : 0 < dt) (hb : 0 ≤ bound) :
    ∃ y : ℚ, 0 ≤ y ∧ response x y a 0 = x*a ∧ bound < (x+y)*dt := by
  refine ⟨(bound+1)/dt, by positivity, by simp [response], ?_⟩
  rw [add_mul, div_mul_cancel₀ _ ht.ne']
  linarith [mul_nonneg hx ht.le]

/-- When the two gains coincide, reallocating the total is invisible. -/
theorem exchange (x y delta a : ℚ) :
    response (x+delta) (y-delta) a a = response x y a a := by
  unfold response
  ring

theorem integrate {x y lo hi dt : ℚ}
    (hlt : lo ≤ x+y) (hgt : x+y ≤ hi) (ht : 0 ≤ dt) :
    lo*dt ≤ x*dt+y*dt ∧ x*dt+y*dt ≤ hi*dt := by
  rw [← add_mul]
  exact ⟨mul_le_mul_of_nonneg_right hlt ht, mul_le_mul_of_nonneg_right hgt ht⟩

/-- Extend a running outer bound over a disjoint interval. Clock alignment
and disjointness have to be checked against the original schedule. -/
theorem accumulate {low total high dt x y lo hi : ℚ}
    (hl : low ≤ total) (hh : total ≤ high)
    (l : lo ≤ x+y) (u : x+y ≤ hi) (t : 0 ≤ dt) :
    low+lo*dt ≤ total+(x*dt+y*dt) ∧ total+(x*dt+y*dt) ≤ high+hi*dt := by
  obtain ⟨p,q⟩ := integrate l u t
  exact ⟨add_le_add hl p, add_le_add hh q⟩

end GeoLean.Numerics.TwoSourceObservation
