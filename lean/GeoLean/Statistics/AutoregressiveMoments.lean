import Mathlib.Data.Nat.Dist
import Mathlib.Probability.Moments.Variance

/-!
# Covariance of a stationary-in-moments AR(1) recurrence

The innovation at step (n) has zero covariance with the initial value and
earlier innovations. Mean and covariance results then follow from the
recurrence and the prescribed innovation variance.
-/

namespace GeoLean.Statistics.AutoregressiveMoments

open MeasureTheory ProbabilityTheory

noncomputable section

variable {Ω : Type*}

def state (ρ : ℝ) (initial : Ω → ℝ) (innovation : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0 => initial
  | n + 1 => fun ω => ρ * state ρ initial innovation n ω + innovation n ω

theorem state_succ (ρ : ℝ) (initial : Ω → ℝ) (innovation : ℕ → Ω → ℝ) (n : ℕ) :
    state ρ initial innovation (n + 1) =
      (fun ω => ρ * state ρ initial innovation n ω) + innovation n := rfl

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {ρ : ℝ} {initial : Ω → ℝ} {innovation : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem state_memLp (h₀ : MemLp initial 2 P) (hε : ∀ n, MemLp (innovation n) 2 P) (n : ℕ) :
    MemLp (state ρ initial innovation n) 2 P := by
  induction n with
  | zero => exact h₀
  | succ n ih => exact (ih.const_mul ρ).add (hε n)

theorem state_mean_zero (h₀ : MemLp initial 2 P) (hε : ∀ n, MemLp (innovation n) 2 P)
    (hm₀ : ∫ ω, initial ω ∂P = 0) (hmε : ∀ n, ∫ ω, innovation n ω ∂P = 0) (n : ℕ) :
    (∫ ω, state ρ initial innovation n ω ∂P) = 0 := by
  induction n with
  | zero => exact hm₀
  | succ n ih =>
    rw [state_succ, integral_add' ((state_memLp (ρ := ρ) h₀ hε n).const_mul ρ |>.integrable (by norm_num))
      ((hε n).integrable (by norm_num)), integral_const_mul, ih, hmε, mul_zero, add_zero]

theorem state_innovation_covariance (h₀ : MemLp initial 2 P) (hε : ∀ n, MemLp (innovation n) 2 P)
    (hc₀ : ∀ j, covariance initial (innovation j) P = 0)
    (hcε : ∀ i j, i < j → covariance (innovation i) (innovation j) P = 0)
    (i j : ℕ) (hij : i ≤ j) : covariance (state ρ initial innovation i) (innovation j) P = 0 := by
  induction i with
  | zero => exact hc₀ j
  | succ i ih =>
    rw [state_succ, covariance_add_left ((state_memLp (ρ := ρ) h₀ hε i).const_mul ρ)
      (hε i) (hε j), covariance_mul_left, ih (Nat.le_of_succ_le hij),
      hcε i j (Nat.lt_of_succ_le hij), mul_zero, add_zero]

theorem state_variance (h₀ : MemLp initial 2 P) (hε : ∀ n, MemLp (innovation n) 2 P)
    (hc₀ : ∀ j, covariance initial (innovation j) P = 0)
    (hcε : ∀ i j, i < j → covariance (innovation i) (innovation j) P = 0)
    (v : ℝ) (hv₀ : variance initial P = v)
    (hvε : ∀ n, variance (innovation n) P = (1 - ρ ^ 2) * v) (n : ℕ) :
    variance (state ρ initial innovation n) P = v := by
  induction n with
  | zero => exact hv₀
  | succ n ih =>
    rw [state_succ, variance_add ((state_memLp (ρ := ρ) h₀ hε n).const_mul ρ) (hε n),
      variance_mul, covariance_mul_left, state_innovation_covariance h₀ hε hc₀ hcε n n le_rfl,
      ih, hvε]
    ring

theorem state_covariance_lag (h₀ : MemLp initial 2 P) (hε : ∀ n, MemLp (innovation n) 2 P)
    (hc₀ : ∀ j, covariance initial (innovation j) P = 0)
    (hcε : ∀ i j, i < j → covariance (innovation i) (innovation j) P = 0)
    (v : ℝ) (hv₀ : variance initial P = v)
    (hvε : ∀ n, variance (innovation n) P = (1 - ρ ^ 2) * v) (n lag : ℕ) :
    covariance (state ρ initial innovation n) (state ρ initial innovation (n + lag)) P =
      ρ ^ lag * v := by
  induction lag with
  | zero =>
    simp only [add_zero, pow_zero, one_mul]
    rw [covariance_self (state_memLp (ρ := ρ) h₀ hε n).aemeasurable,
      state_variance h₀ hε hc₀ hcε v hv₀ hvε]
  | succ lag ih =>
    rw [show n + (lag + 1) = (n + lag) + 1 by omega, state_succ,
      covariance_add_right (state_memLp (ρ := ρ) h₀ hε n)
        ((state_memLp (ρ := ρ) h₀ hε (n + lag)).const_mul ρ) (hε (n + lag)),
      covariance_mul_right, state_innovation_covariance h₀ hε hc₀ hcε n (n + lag) (by omega),
      ih, pow_succ]
    ring

theorem state_covariance (h₀ : MemLp initial 2 P) (hε : ∀ n, MemLp (innovation n) 2 P)
    (hc₀ : ∀ j, covariance initial (innovation j) P = 0)
    (hcε : ∀ i j, i < j → covariance (innovation i) (innovation j) P = 0)
    (v : ℝ) (hv₀ : variance initial P = v)
    (hvε : ∀ n, variance (innovation n) P = (1 - ρ ^ 2) * v) (i j : ℕ) :
    covariance (state ρ initial innovation i) (state ρ initial innovation j) P =
      ρ ^ (i.dist j) * v := by
  have h (a b : ℕ) (hab : a ≤ b) :
      covariance (state ρ initial innovation a) (state ρ initial innovation b) P =
        ρ ^ (b - a) * v := by
    have hlag := state_covariance_lag h₀ hε hc₀ hcε v hv₀ hvε a (b - a)
    rw [Nat.add_sub_of_le hab] at hlag
    exact hlag
  rcases le_total i j with hle | hle
  · rw [Nat.dist_eq_sub_of_le hle]
    exact h i j hle
  · rw [Nat.dist_eq_sub_of_le_right hle, covariance_comm]
    exact h j i hle

end

end GeoLean.Statistics.AutoregressiveMoments
