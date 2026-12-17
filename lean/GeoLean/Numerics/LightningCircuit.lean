import Mathlib.Tactic

namespace GeoLean.Numerics.LightningCircuit

/-- Two conditionally competing volumes and a surviving branch. -/
theorem competing (a b c d : ℚ) :
    a+b+(1-a-b)*c+(1-a-b)*d+(1-a-b)*(1-c-d) = 1 := by ring

/-- An internal transfer drops out when the reservoirs are added. -/
theorem inventory (q r u leak flash up bg other fair : ℚ) :
    (q+u-leak-flash)+(r+bg+leak+up*flash-other-fair) -
      (q+r) = u+bg-other-fair-(1-up)*flash := by ring

theorem linear_return (q n k : ℚ) (hk : 0 ≤ k) :
    (q+n)/(1+k) - q = n-k*((q+n)/(1+k)) := by
  have hn : 1+k ≠ 0 := by positivity
  field_simp
  <;> ring

/-- The continuous retention bounds are premises, including the retained
fraction of additions under an unknown within-bin injection time. -/
theorem return_radius (q n k a b : ℚ)
    (hq : 0 ≤ q) (hn : 0 ≤ n) (hk : 0 ≤ k)
    (ha : 1-k ≤ a) (ha' : a ≤ 1/(1+k))
    (hb : 1-k ≤ b) (hb' : b ≤ 1) :
    |(q+n)/(1+k)-(a*q+b*n)| ≤ k*k*q+k*n := by
  have pos : 0 < 1+k := by positivity
  have denom : a*(1+k) ≤ 1 := (le_div_iff₀ pos).mp ha'
  have low : (1-k)*(q+n) ≤ a*q+b*n := by
    rw [mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right ha hq) (mul_le_mul_of_nonneg_right hb hn)
  have high : (a*q+b*n)*(1+k) ≤ q+n*(1+k) := by
    calc
      _ = a*(1+k)*q+b*(n*(1+k)) := by ring
      _ ≤ _ := by
        simpa using add_le_add (mul_le_mul_of_nonneg_right denom hq)
          (mul_le_mul_of_nonneg_right hb' (mul_nonneg hn pos.le))
  apply abs_le.mpr
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ pos]
    nlinarith only [high, mul_nonneg (mul_nonneg (sq_nonneg k) hq) pos.le,
      mul_nonneg (sq_nonneg k) hn]
  · rw [sub_le_iff_le_add, div_le_iff₀ pos]
    nlinarith only [mul_le_mul_of_nonneg_right low pos.le,
      mul_nonneg (mul_nonneg (sq_nonneg k) hk) hq, mul_nonneg hk hn]

theorem paired_gain (n m p q : ℚ) :
    (m+1-2*q)-(n+1-2*p) = m-n+2*(p-q) := by ring

theorem straddles (r l u s : ℚ) (h : r-u < s) (g : s ≤ r-l) :
    ∃ a b, r-u ≤ a ∧ a < s ∧ s ≤ b ∧ b ≤ r-l :=
  ⟨r-u,r-l,le_rfl,h,g,le_rfl⟩

end GeoLean.Numerics.LightningCircuit
