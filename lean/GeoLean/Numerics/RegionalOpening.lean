import Mathlib.Tactic

/-!
Terminal channel volumes and opening-flow uncertainty for the native
regional catchment calculation. Areas are positive. Depths are in m,
volumes in m³, rates in reciprocal seconds. These inequalities do not
supply a field estimate, a watershed graph or a continuous-flow proof.
-/
namespace GeoLean.Numerics.RegionalOpening

/-- A nonnegative quantity and a two-sided error imply this lower bound. -/
theorem supported_minimum {actual nominal radius : ℚ}
    (pos : 0 ≤ actual) (h : |actual - nominal| ≤ radius) :
    max 0 (nominal - radius) ≤ actual := by
  exact max_le pos (by linarith [(abs_le.mp h).1])

def jump (depth upstream released withdrawn area : ℚ) : ℚ :=
  depth + (upstream + released - withdrawn) / area

/-- This test is sufficient even if all lower deliveries occur
together with the highest withdrawal. It presumes ordered jumps at
the end of a slab. It does not license moving a window mean there. -/
theorem safe_withdrawal {x xc ex u uc eu v vc ev w wc ew area : ℚ}
    (ha : 0 < area) (hx : 0 ≤ x) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (dx : |x - xc| ≤ ex) (du : |u - uc| ≤ eu) (dv : |v - vc| ≤ ev)
    (dw : |w - wc| ≤ ew)
    (reserve : wc + ew ≤ max 0 (xc - ex) * area + max 0 (uc - eu) + max 0 (vc - ev)) :
    0 ≤ jump x u v w area := by
  have sx := mul_le_mul_of_nonneg_right (supported_minimum hx dx) ha.le
  have su := supported_minimum hu du
  have sv := supported_minimum hv dv
  have h : -x ≤ (u + v - w) / area := by
    apply (le_div_iff₀ ha).2
    linarith [(abs_le.mp dw).2]
  unfold jump
  linarith

/-- No independence assumption between the three volume errors. -/
theorem jump_error {x xc ex u uc eu v vc ev w wc ew area : ℚ}
    (ha : 0 < area) (dx : |x - xc| ≤ ex) (du : |u - uc| ≤ eu)
    (dv : |v - vc| ≤ ev) (dw : |w - wc| ≤ ew) :
    |jump x u v w area - jump xc uc vc wc area| ≤ ex + (eu + ev + ew) / area := by
  have triangle : |(u + v - w) - (uc + vc - wc)| ≤ eu + ev + ew := by
    rw [abs_le] at du dv dw ⊢
    constructor <;> linarith
  have bound := div_le_div_of_nonneg_right triangle ha.le
  rw [show jump x u v w area - jump xc uc vc wc area =
        (x - xc) + ((u + v - w) - (uc + vc - wc)) / area by unfold jump; ring]
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_of_pos ha]
  exact add_le_add dx bound

/-- Supremum bound for a linear functional using a single joint
absolute error on four stores, including correlated perturbations. -/
theorem initial_outlet_error {a b c d x y z w L radius : ℚ}
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hc : |c| ≤ L) (hd : |d| ≤ L)
    (size : |x| + |y| + |z| + |w| ≤ radius) :
    |a*x + b*y + c*z + d*w| ≤ L * radius := by
  have h₁ := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hb (abs_nonneg y)
  have h₃ := mul_le_mul_of_nonneg_right hc (abs_nonneg z)
  have h₄ := mul_le_mul_of_nonneg_right hd (abs_nonneg w)
  have hs := mul_le_mul_of_nonneg_left size ((abs_nonneg a).trans ha)
  rw [← abs_mul] at h₁ h₂ h₃ h₄
  linarith [abs_add_le (a*x) (b*y), abs_add_le (a*x+b*y) (c*z),
    abs_add_le (a*x+b*y+c*z) (d*w)]

/-- The same conditional weather masses can be used for every
regional scenario only under the stated factorization. This is
a normalization identity, not a calibration guarantee. -/
theorem joint_mass {ι κ : Type} (sites : Finset ι) (storms : Finset κ)
    (s : ι → ℚ) (p : ι → κ → ℚ) (hs : ∑ i ∈ sites, s i = 1)
    (hp : ∀ i ∈ sites, ∑ j ∈ storms, p i j = 1) :
    (∑ i ∈ sites, ∑ j ∈ storms, s i * p i j) = 1 := by
  calc
    _ = ∑ i ∈ sites, s i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, hp i hi, mul_one]
    _ = 1 := hs

end GeoLean.Numerics.RegionalOpening
