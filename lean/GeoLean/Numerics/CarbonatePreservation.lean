import Mathlib.Tactic

/-!
Cell volumes in m³. Losses use the same reference volume as gross
production. Pore shortening is applied after accommodation clipping.
The local pressure comparison uses total pressure in Pa. These statements
are conditional on the observation and evolution equations below.
-/
namespace GeoLean.Numerics.CarbonatePreservation

def net (gross imported removed sent capacity shortening : ℚ) : ℚ :=
  let retained := min (gross - sent - removed + imported) capacity
  retained - retained * shortening

/-- A spatially local null direction survives both the accommodation cap
and subsequent compaction. Physical nonnegativity must hold in both cases. -/
theorem budget_equivalent (g i r e a c dr de : ℚ) :
    net (g + dr + de) i (r + dr) (e + de) a c = net g i r e a c := by
  unfold net
  rw [show g + dr + de - (e + de) - (r + dr) + i = g - e - r + i by ring]

/-- When the column fills, even fixed losses can conceal extra production. -/
theorem capacity_equivalent {g h i r e a c : ℚ}
    (hg : a ≤ g - e - r + i) (hh : a ≤ h - e - r + i) :
    net g i r e a c = net h i r e a c := by
  simp [net, min_eq_right hg, min_eq_right hh]

/-- If no clipping is active, the uncertainty on retained sediment before
shortening is amplified by 1/(1-c). Loss uncertainty remains additive.
Both hypotheses must share imports and the shortening coefficient. -/
theorem ambiguity_bound {g h i r s e f a c y ε δ : ℚ}
    (hc : c < 1)
    (hg : g - e - r + i ≤ a) (hh : h - f - s + i ≤ a)
    (ug : |net g i r e a c - y| ≤ ε) (uh : |net h i s f a c - y| ≤ ε)
    (loss : |(e + r) - (f + s)| ≤ δ) :
    |g - h| ≤ 2 * ε / (1 - c) + δ := by
  simp only [net, min_eq_left hg, min_eq_left hh, abs_le] at ug uh
  obtain ⟨lo, hi⟩ := abs_le.mp loss
  have pos : 0 < 1 - c := by linarith
  rw [abs_le]
  constructor
  · have H : h - g - δ ≤ 2 * ε / (1 - c) := by
      apply (le_div_iff₀ pos).2
      linarith only [ug.1, uh.2, mul_le_mul_of_nonneg_right lo pos.le]
    linarith
  · have H : g - h - δ ≤ 2 * ε / (1 - c) := by
      apply (le_div_iff₀ pos).2
      linarith only [ug.2, uh.1, mul_le_mul_of_nonneg_right hi pos.le]
    linarith

/-- Forecasts farther apart than twice the measurement allowance cannot
both match one direct datum with that allowance. -/
theorem direct_exclusion {g h obs ε : ℚ} (gap : 2 * ε < h - g)
    (a : |g - obs| ≤ ε) : ¬ |h - obs| ≤ ε := by
  intro b
  linarith [(abs_le.mp a).1, (abs_le.mp b).2]

/-- The shared part of an age or depth error cancels in a difference.
Satisfying this pairwise restriction alone does not establish eligibility. -/
theorem shared_offset {r s bias ε : ℚ}
    (a : |r - bias| ≤ ε) (b : |s - bias| ≤ ε) :
    |r - s| ≤ 2 * ε := by
  rw [abs_le] at a b ⊢
  constructor <;> linarith

def holds (wasIntact : Prop) (pressure strength : ℚ) : Prop :=
  wasIntact ∧ pressure ≤ strength

/-- The seal survives every pressure in the closed error band exactly
when its upper endpoint is safe and the previous seal was intact. -/
theorem robust_seal {intact : Prop} {p strength ε : ℚ} (he : 0 ≤ ε) :
    (∀ q : ℚ, |q - p| ≤ ε → holds intact q strength) ↔
      holds intact (p + ε) strength := by
  constructor
  · intro all
    apply all
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨past, upper⟩ q hq
    exact ⟨past, by linarith [(abs_le.mp hq).2]⟩

/-- At the lower endpoint equality still permits an intact seal.
Strict separation on the upper side permits breach. -/
theorem ambiguous_breach {p strength ε : ℚ}
    (left : p - ε ≤ strength) (right : strength < p + ε) :
    ∃ u v : ℚ, |u - p| ≤ ε ∧ |v - p| ≤ ε ∧
      holds True u strength ∧ ¬ holds True v strength := by
  refine ⟨p - ε, p + ε, ?_, ?_, ⟨trivial, left⟩, ?_⟩
  · rw [abs_le]
    constructor <;> linarith
  · rw [abs_le]
    constructor <;> linarith
  · exact fun h => (not_le.mpr right) h.2

end GeoLean.Numerics.CarbonatePreservation
