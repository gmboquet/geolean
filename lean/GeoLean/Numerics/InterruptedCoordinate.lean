import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Conditional arithmetic for a monotone coordinate interrupted by a missing
span. All arguments refer to the same units, epoch and coherent draw. -/
namespace GeoLean.Numerics.InterruptedCoordinate

def value (a b h x u : ℝ) : ℝ := a + (b - a - h) * x + h * u

theorem endpoints (a b h : ℝ) :
    value a b h 0 0 = a ∧ value a b h 1 1 = b := by
  unfold value
  constructor <;> ring

theorem commonShift (a b h x u y v c : ℝ) :
    value (a+c) (b+c) h x u - value (a+c) (b+c) h y v =
      value a b h x u - value a b h y v := by
  unfold value
  ring

theorem ordered {a b h x u y v : ℝ} (h0 : 0 ≤ h) (span : h ≤ b-a)
    (space : x ≤ y) (phase : u ≤ v) :
    value a b h x u ≤ value a b h y v := by
  have d := mul_le_mul_of_nonneg_left space (show 0 ≤ b-a-h by linarith)
  have e := mul_le_mul_of_nonneg_left phase h0
  unfold value
  linarith

/-- At fixed anchor ages the change above the jump is negative and the
change below it is positive, apart from endpoints and zero length. -/
theorem edit (a b h x u : ℝ) :
    value a b h x u - value a b 0 x 0 = h * (u-x) := by
  unfold value
  ring

theorem twoOrders {a b h x resolution : ℝ} (positive : 0 < resolution)
    (wide : resolution ≤ h) :
    ∃ first second : ℝ, first ∈ Set.Icc 0 1 ∧ second ∈ Set.Icc 0 1 ∧
      resolution ≤ value a b h x first - value a b h x second ∧
      value a b h x second - value a b h x first ≤ -resolution ∧
      0 < value a b h x first - value a b h x second := by
  refine ⟨1, 0, ⟨zero_le_one, le_rfl⟩, ⟨le_rfl, zero_le_one⟩, ?_, ?_, ?_⟩
  all_goals unfold value; linarith

/-- A finite split-conformal order statistic at 9/10 requires at least
nine independent calibration units. This does not prove exchangeability. -/
theorem rankAvailable (n : ℕ) :
    (∃ k : ℕ, k ≤ n ∧ 9 * (n+1) ≤ 10*k) ↔ 9 ≤ n := by
  constructor
  · rintro ⟨k,hk,ht⟩
    omega
  · intro h
    exact ⟨n, le_rfl, by omega⟩

/-- The retained 95 percent target needs nineteen independent units. -/
theorem primaryRankAvailable (n : ℕ) :
    (∃ k : ℕ, k ≤ n ∧ 19 * (n+1) ≤ 20*k) ↔ 19 ≤ n := by
  constructor
  · rintro ⟨k,hk,ht⟩
    omega
  · intro h
    exact ⟨n, le_rfl, by omega⟩

/-- The pairwise spread in an empirical CRPS is constant in the reading.
Its remaining term is a weighted mean of absolute errors. -/
theorem meanShift {ι : Type} (s : Finset ι) (w x : ι → ℝ)
    (nonneg : ∀ i ∈ s, 0 ≤ w i) (total : ∑ i ∈ s, w i = 1)
    {y z r : ℝ} (uncertain : |y-z| ≤ r) :
    (∑ i ∈ s, w i * |x i - y|) ≤ (∑ i ∈ s, w i * |x i - z|) + r := by
  calc
    _ ≤ ∑ i ∈ s, (w i * |x i - z| + w i * r) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (nonneg i hi)
      have triangle := abs_sub_le (x i) z y
      rw [abs_sub_comm z y] at triangle
      linarith
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, total, one_mul]

theorem pairedGain {base baseTrue changed changedTrue r : ℝ}
    (left : |baseTrue-base| ≤ r) (right : |changedTrue-changed| ≤ r) :
    base-changed-2*r ≤ baseTrue-changedTrue ∧ baseTrue-changedTrue ≤ base-changed+2*r := by
  rw [abs_le] at left right
  constructor <;> linarith

end GeoLean.Numerics.InterruptedCoordinate
