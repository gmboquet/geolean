import Mathlib.Tactic

/-! Conservative mixing and measurement bounds. All calcium concentrations
are in micromoles per kg water, not per kg of solution. -/
namespace GeoLean.Geochemistry.ReactiveTransport.CalciteFlow

/-- Integral calcium balance for a steady cell including possible change
of water mass. Extent is signed, positive when the solid dissolves. -/
theorem steady {water fresh salt x c y extent : ℝ}
    (mix : c = (1-x)*fresh + x*salt) (balance : water*y = c + extent) :
    extent = y - ((1-x)*fresh + x*salt) + (water-1)*y := by
  rw [← mix]
  linear_combination -balance

theorem mix_upper {f s x a b z : ℝ} (hf : f ≤ a) (hs : s ≤ b)
    (order : a ≤ b) (frac : 0 ≤ x ∧ x ≤ 1) (hi : x ≤ z) :
    (1-x)*f + x*s ≤ (1-z)*a + z*b := by
  have h₁ := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr frac.2)
  have h₂ := mul_le_mul_of_nonneg_left hs frac.1
  have h₃ := mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr order)
  linarith

theorem mix_lower {f s x a b z : ℝ} (hf : a ≤ f) (hs : b ≤ s)
    (order : a ≤ b) (frac : 0 ≤ x ∧ x ≤ 1) (lo : z ≤ x) :
    (1-z)*a + z*b ≤ (1-x)*f + x*s := by
  have h₁ := mul_le_mul_of_nonneg_left hf (sub_nonneg.mpr frac.2)
  have h₂ := mul_le_mul_of_nonneg_left hs frac.1
  have h₃ := mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr order)
  linarith

/-- A minimum positive excess of exported solute over inlet supply
requires a source even with uncertain water retention. -/
theorem source_floor {inlet outlet water source a b lo : ℝ}
    (input : inlet ≤ a) (output : b ≤ outlet) (minimum : lo ≤ water)
    (positive : 0 ≤ b) (water_floor : 0 ≤ lo)
    (balance : water * outlet = inlet + source) : lo * b - a ≤ source := by
  have h := mul_le_mul minimum output positive (water_floor.trans minimum)
  linarith

/-- At the lowest flow in experiment 8, even the larger of two permissible
inlets requires a positive source under a 0.1 percent water-loss allowance.
That allowance is a premise. It is not a measurement. -/
theorem slow_stage {f s x c y water extent : ℝ}
    (fresh : f ≤ 529.5 * 1.03) (salt : s ≤ 3705 * 1.03)
    (frac : 0 ≤ x ∧ x ≤ 1) (hi : x ≤ 0.0745 * 1.03 / 0.97)
    (inlet : c ≤ 771.5 * 1.03 ∨ c = (1-x)*f + x*s)
    (outlet : 888.5 * 0.97 ≤ y) (kept : 0.999 ≤ water)
    (balance : water*y = c + extent) : 56.8 < extent := by
  have h := mix_upper fresh salt (by norm_num) frac hi
  have h' := mul_le_mul kept outlet (by norm_num) (by linarith)
  rcases inlet with small|same <;> linarith

/-- In the first experiment the printed mixing fraction implies too much
inlet calcium for the reported inlet under the same allowances. -/
theorem inlet_conflict {f s x c : ℝ}
    (fresh : 528.5 * 0.97 ≤ f) (salt : 3695 * 0.97 ≤ s)
    (frac : 0 ≤ x ∧ x ≤ 1) (lo : 0.1665 * 0.97 / 1.03 ≤ x)
    (inlet : c ≤ 878.5 * 1.03) :
    89 < (1-x)*f + x*s - c := by
  have h := mix_lower fresh salt (by norm_num) frac lo
  linarith

end GeoLean.Geochemistry.ReactiveTransport.CalciteFlow
