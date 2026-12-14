import GeoLean.Statistics.ClassificationMetrics

/-! Finite support for held-well accuracy.
Values v use hundredths of one percent. Plot differences in the signed accuracy example
use 37 pixels per percentage point. Attribution of the same depth keys,
plot centroids, labels and training configurations is an empirical premise.
-/

namespace GeoLean.Statistics.ClassificationMetrics.WellLogSupport

/-- The nearest integer to v*n/10000 suffices to check if one of
the possible hit counts rounds to v. Ties can round in either direction. -/
theorem attainable (n v : ℕ) (hv : v ≤ 10000) :
    (∃ hits : ℕ, hits ≤ n ∧ 20000*hits ≤ 2*(n*v)+n ∧
      2*(n*v) ≤ 20000*hits+n) ↔
    2 * min (n*v % 10000) (10000 - n*v % 10000) ≤ n := by
  have h : n*v ≤ n*10000 := Nat.mul_le_mul_left _ hv
  constructor
  · rintro ⟨k,hk,le,ge⟩
    omega
  · intro ok
    use (n*v+5000)/10000
    omega

/-- Equal-depth accuracy pooled over a test set containing two disjoint
wells. All other depths can be labelled correctly in the best case. -/
theorem error_floor (nA nB a b residual total : ℕ)
    (partition : total = a + b + residual)
    (a_bound : 417*nA ≤ 3700*a) (b_bound : 186*nB ≤ 3700*b) :
    417*nA + 186*nB ≤ 3700*total := by omega

/-- If a common table roster has the 7,695-row size, the separate integer
test-size enumeration gives these extremal sizes for the three splits.
At ±16 pixels, ANN errors on F18 and F9 together exceed the upper bound
for their superset. 94.15% rounded implies errors at most 1171/20000. -/
theorem pooled_contradiction (nA nB n a b rest errors : ℕ)
    (sizeA : 2080 ≤ nA) (sizeB : 2199 ≤ nB) (size : n ≤ 5556)
    (a_y : (443-10-16)*nA ≤ 3700*a) (b_y : (212-10-16)*nB ≤ 3700*b)
    (partition : errors = a+b+rest)
    (printed : 20000*errors ≤ 1171*n) : False := by
  have bound := error_floor nA nB a b rest errors partition a_y b_y
  omega

/-- A sign reversal for ANN from one to seven training wells.
The 32-pixel allowance covers errors of 16 pixels at either endpoint.
The residuals include changes to both the training and test comparisons. -/
theorem opposite_changes (first9 last9 first18 last18 : ℚ)
    (f9 : |37*(last9-first9) - (192-145)| ≤ 32)
    (f18 : |37*(last18-first18) - (338-550)| ≤ 32) :
    15/37 ≤ last9-first9 ∧ last18-first18 ≤ -180/37 := by
  constructor
  · linarith [(abs_le.mp f9).1]
  · linarith [(abs_le.mp f18).2]

/-- Sharp single-direction disagreement range. A paired confusion table
exists precisely when a proposed loss of previously correct classifications
lies in the intersection of these four margins. -/
theorem lost_hits_iff (n before after lost : ℕ)
    (b : before ≤ n) (a : after ≤ n) :
    (∃ same gained neither : ℕ,
        before = same + lost ∧ after = same + gained ∧
        n = same + lost + gained + neither) ↔
    max 0 (before-after) ≤ lost ∧ lost ≤ min before (n-after) := by
  constructor
  · rintro ⟨s,g,u,h₁,h₂,h₃⟩
    omega
  · intro h
    exact ⟨before-lost, after-(before-lost), n-after-lost, by omega, by omega, by omega⟩


end GeoLean.Statistics.ClassificationMetrics.WellLogSupport
