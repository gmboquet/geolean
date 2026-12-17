import Mathlib.Tactic

/-!
Two subareas with a known area-weighted depth. The units of R, x, y
and h must agree. The subsequent readout is affine in the two
area-weighted contributions. No rainfall or routing law is inferred.
-/
namespace GeoLean.Numerics.RainfallSupport

def feasible (a R x y : ℚ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ a * x + (1 - a) * y = R

/-- With no further restrictions the attainable depths in the first
cell are exactly the closed interval from zero to R/a. -/
theorem local_range {a R x : ℚ} (ha : 0 < a) (hb : a < 1) :
    (∃ y, feasible a R x y) ↔ 0 ≤ x ∧ x ≤ R / a := by
  constructor
  · rintro ⟨y, hx, hy, sum⟩
    refine ⟨hx, (le_div_iff₀ ha).2 ?_⟩
    linarith [mul_nonneg (sub_nonneg.mpr hb.le) hy]
  · rintro ⟨hx, bound⟩
    have pos : 0 < 1 - a := by linarith
    have left : 0 ≤ R - a * x := by
      linarith [(le_div_iff₀ ha).1 bound]
    refine ⟨(R - a * x) / (1 - a), hx, div_nonneg left pos.le, ?_⟩
    have nz := pos.ne'
    field_simp
    <;> ring

/-- An inclusive local threshold can be reached and missed for the
same regional report exactly when it lies in the indicated range. -/
theorem conflicting_events {a R h : ℚ} (ha : 0 < a) (hb : a < 1) :
    ((∃ x y, feasible a R x y ∧ x < h) ∧
     (∃ x y, feasible a R x y ∧ h ≤ x)) ↔ 0 < h ∧ a * h ≤ R := by
  constructor
  · rintro ⟨⟨x, y, f, lo⟩, ⟨u, v, g, hi⟩⟩
    have b := ((local_range ha hb).mp ⟨v, g⟩).2
    have z := (le_div_iff₀ ha).1 (hi.trans b)
    exact ⟨lt_of_le_of_lt f.1 lo, by linarith⟩
  · rintro ⟨hpos, cap⟩
    have upper : h ≤ R / a := (le_div_iff₀ ha).2 (by linarith)
    obtain ⟨y, f⟩ := (local_range ha hb).mpr ⟨le_refl 0, hpos.le.trans upper⟩
    obtain ⟨v, g⟩ := (local_range ha hb).mpr ⟨hpos.le, upper⟩
    exact ⟨⟨0, y, f, hpos⟩, ⟨h, v, g, le_refl h⟩⟩

def response (a u v x y : ℚ) : ℚ :=
  u * (a * x) + v * ((1 - a) * y)

/-- Between two storms of equal regional depth the change at a fixed
receiver is controlled by the difference in sensitivities, exactly. -/
theorem spatial_difference {a R x y p q : ℚ}
    (f : feasible a R x y) (g : feasible a R p q) (u v : ℚ) :
    response a u v x y - response a u v p q =
      (u - v) * (a * (x - p)) := by
  unfold response
  linear_combination v * f.2.2 - v * g.2.2

theorem equal_response {a R x y p q : ℚ}
    (f : feasible a R x y) (g : feasible a R p q) (u : ℚ) :
    response a u u x y = response a u u p q := by
  apply sub_eq_zero.mp
  rw [spatial_difference f g, sub_self, zero_mul]

/-- Pairwise spread from the remaining ambiguity in the local depth.
The pair bound d can be twice the single instrument error if both
predictions match the same observation. -/
theorem response_spread {a R x y p q d : ℚ}
    (f : feasible a R x y) (g : feasible a R p q) (u v : ℚ)
    (hd : |x - p| ≤ d) :
    |response a u v x y - response a u v p q| ≤ |u - v| * (|a| * d) := by
  rw [spatial_difference f g, abs_mul, abs_mul a]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hd (abs_nonneg _)) (abs_nonneg _)

/-- With an unresolved binary reference the two possible reductions in
Brier loss have opposite signs for a strict probability increase. -/
theorem gain_reversal {p q : ℚ} (hp : 0 ≤ p) (hq : q ≤ 1) (up : p < q) :
    p ^ 2 - q ^ 2 < 0 ∧ 0 < (1 - p) ^ 2 - (1 - q) ^ 2 := by
  have h₁ : 0 < q + p := by linarith
  have h₂ : 0 < 2 - p - q := by linarith
  constructor
  · linarith [mul_pos (sub_pos.mpr up) h₁]
  · linarith [mul_pos (sub_pos.mpr up) h₂]

end GeoLean.Numerics.RainfallSupport
