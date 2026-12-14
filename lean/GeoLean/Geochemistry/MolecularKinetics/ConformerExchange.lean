import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
A conditional barrier bound and a three-state site balance for hydrolysis.
E is the potential on one segment parameterized on the unit interval.
No bound on its curvature is inferred merely from the endpoint values.
-/

namespace GeoLean.Geochemistry.MolecularKinetics.ConformerExchange

/-- If the quadratic shift makes E convex, the gap to the larger endpoint
is at most M/8. For a segment of width h, M may be h² times a bound
on negative curvature in the original parameter. -/
theorem segment_bound {E : ℝ → ℝ} {M B t : ℝ}
    (shifted : ConvexOn ℝ (Set.Icc (0:ℝ) 1) (fun s => E s + M * s^2 / 2))
    (M0 : 0 ≤ M) (left : E 0 ≤ B) (right : E 1 ≤ B)
    (t0 : 0 ≤ t) (t1 : t ≤ 1) : E t ≤ B + M / 8 := by
  have h := shifted.2 (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 by constructor <;> norm_num)
    (sub_nonneg.mpr t1) t0 (by ring)
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add] at h
  have p := mul_le_mul_of_nonneg_left left (sub_nonneg.mpr t1)
  have q := mul_le_mul_of_nonneg_left right t0
  have r := mul_nonneg M0 (sq_nonneg (2*t-1))
  linarith

/-- At steady state a product regenerates the initial site. k,b are the
forward and reverse attack rates, r,s the rearrangement rates, c cleavage. -/
theorem site_balance {k b r s c A I J F N : ℝ}
    (sites : A + I + J = N)
    (attack : k*A - b*I = F) (exchange : r*I - s*J = F)
    (cleavage : c*J = F) :
    F * (r*c + (k+b)*c + k*r + (k+b)*s) = N*k*r*c := by
  linear_combination k*r*c*sites - r*c*attack - (k+b)*c*exchange
    - (k*r+(k+b)*s)*cleavage

/-- Site-time demand per successful event. The three terms scale inversely
with a common multiplier on both directions of the corresponding step. -/
theorem demand {k b r s c F N : ℝ} (hk : 0 < k) (hr : 0 < r) (hc : 0 < c)
    (flux : F * (r*c + (k+b)*c + k*r + (k+b)*s) = N*k*r*c) :
    N = F * (1/k + (k+b)/(k*r) + (k*r+(k+b)*s)/(k*r*c)) := by
  field_simp
  linarith

/-- Attack has the largest demand precisely under these two rate inequalities. -/
theorem attack_dominates {k b r s c : ℝ} (hk : 0 < k) (hr : 0 < r) (hc : 0 < c) :
    ((k+b)/(k*r) ≤ 1/k ∧ (k*r+(k+b)*s)/(k*r*c) ≤ 1/k) ↔
    (k+b ≤ r ∧ k*r+(k+b)*s ≤ r*c) := by
  rw [div_le_div_iff₀ (mul_pos hk hr) hk,
      div_le_div_iff₀ (mul_pos (mul_pos hk hr) hc) hk]
  constructor
  · rintro ⟨u, v⟩
    exact ⟨le_of_mul_le_mul_right (by linarith) hk, le_of_mul_le_mul_right (by linarith) hk⟩
  · rintro ⟨u, v⟩
    constructor
    · linarith [mul_le_mul_of_nonneg_right u hk.le]
    · linarith [mul_le_mul_of_nonneg_right v hk.le]

/-- Even the slowest forward rate need not set the largest demand. -/
theorem slowest_counterexample :
    (1:ℝ) < 2 ∧ (1:ℝ) < 3 ∧ ¬ ((1+4:ℝ)/(1*2) ≤ 1/1) := by
  norm_num

/-- Detailed-balance weights. a,i,j belong to the three wells and p,q,u
to attack, rearrangement and cleavage transition states, respectively. -/
theorem weighted_demand {a i j p q u : ℝ}
    (ha : 0 < a) (hi : 0 < i) (hj : 0 < j)
    (hp : 0 < p) (hq : 0 < q) (hu : 0 < u) :
    1/(p/a) = a/p ∧
    (p/a+p/i)/((p/a)*(q/i)) = (a+i)/q ∧
    ((p/a)*(q/i)+(p/a+p/i)*(q/j))/((p/a)*(q/i)*(u/j)) = (a+i+j)/u := by
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- A sufficient condition accounting for occupancy of the intermediate wells.
The hypotheses are bounds on the thermal weights, not on the bare barriers. -/
theorem dominant_fraction {a i j p q u ε : ℝ}
    (ha : 0 < a) (hp : 0 < p) (hq : 0 < q) (hu : 0 < u)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (he : 0 ≤ ε)
    (h1 : p*(a+i) ≤ ε*a*q) (h2 : p*(a+i+j) ≤ ε*a*u) :
    1/(1+2*ε) ≤ (a/p)/(a/p + (a+i)/q + (a+i+j)/u) := by
  have hq' : (a+i)/q ≤ ε*a/p := by
    rw [div_le_div_iff₀ hq hp]
    linarith
  have hu' : (a+i+j)/u ≤ ε*a/p := by
    rw [div_le_div_iff₀ hu hp]
    linarith
  have ht : 0 < a/p + (a+i)/q + (a+i+j)/u := by positivity
  have hd : 0 < 1+2*ε := by positivity
  rw [div_le_div_iff₀ hd ht]
  have h : ε*a/p = ε*(a/p) := by ring
  rw [h] at hq' hu'
  linarith

/-- Completing the square converts a *uniform* local strong-convexity
estimate into a bound on the energy error. A point Hessian does not imply
the hypothesis. d is the distance to a minimizer and g bounds the force. -/
theorem energy_remainder {m g d E Emin : ℝ} (hm : 0 < m)
    (localModel : E - Emin ≤ g*d - m*d^2/2) :
    E - Emin ≤ g^2/(2*m) := by
  apply localModel.trans
  rw [le_div_iff₀ (by positivity : 0 < 2*m)]
  nlinarith [sq_nonneg (g-m*d)]

/-- A uniform monotonicity modulus and a force bound control displacement. -/
theorem distance_remainder {m g d : ℝ} (hm : 0 < m) (hg : 0 ≤ g)
    (hd : 0 ≤ d) (gradientBound : m*d^2 ≤ g*d) : d ≤ g/m := by
  rcases hd.eq_or_lt with h | h
  · rw [← h]
    exact div_nonneg hg hm.le
  rw [le_div_iff₀ hm]
  apply le_of_mul_le_mul_right _ h
  linarith

/-- S denotes a sum of well weights. If numerator weights increase by
at most C and denominator weights decrease by at most the same factor,
either competing demand ratio increases by at most C^4. -/
theorem ratio_uncertainty {p S a q p' S' a' q' C : ℝ}
    (hp : 0 < p) (hS : 0 < S) (ha : 0 < a) (hq : 0 < q)
    (hS' : 0 < S') (ha' : 0 < a') (hq' : 0 < q') (hC : 0 < C)
    (pBound : p' ≤ C*p) (sBound : S' ≤ C*S)
    (aBound : a ≤ C*a') (qBound : q ≤ C*q') :
    p'*S'/(a'*q') ≤ C^4*(p*S/(a*q)) := by
  rw [← mul_div_assoc, div_le_div_iff₀ (mul_pos ha' hq') (mul_pos ha hq)]
  calc
    _ ≤ (C*p)*(C*S)*(C*a'*(C*q')) := by gcongr
    _ = _ := by ring

/-- An already lower branch cannot converge by nonincreasing energy to a
higher reference even allowing the stated error on both evaluations. -/
theorem exclude_higher_endpoint {E : ℕ → ℝ} {n : ℕ} {target current reference δ : ℝ}
    (down : Antitone E) (sample : E n ≤ current + δ)
    (bound : reference - δ ≤ target) (gap : current + 2*δ < reference) :
    ¬ Filter.Tendsto E Filter.atTop (nhds target) := by
  intro h
  have hu : target ≤ E n := le_of_tendsto h (Filter.eventually_atTop.2
    ⟨n, fun _ hge => down hge⟩)
  linarith

end GeoLean.Geochemistry.MolecularKinetics.ConformerExchange
