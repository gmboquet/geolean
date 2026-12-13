import Mathlib.Tactic

/-! # Propagation of transport errors

Write a row of an implicit transport matrix as a positive row sum times
the local field plus nonnegative multiples of neighbor differences.
The forcing can combine previous storage errors, changes of coefficients,
quadrature and solver residuals. These estimates require a bound on each
such term to bound the physical output. -/
namespace GeoLean.Geochemistry.ReactiveTransport.TransportError

variable {V : Type} [Fintype V]

def row (s : V → ℝ) (g : V → V → ℝ) (v : V → ℝ) (i : V) : ℝ :=
  s i * v i + ∑ j, g i j * (v i - v j)

/-- Discrete minimum principle for a strictly dominant donor matrix. -/
theorem comparison (s : V → ℝ) (g : V → V → ℝ) (x y : V → ℝ)
    (pos : ∀ i, 0 < s i) (sign : ∀ i j, 0 ≤ g i j)
    (order : ∀ i, row s g x i ≤ row s g y i) : ∀ i, x i ≤ y i := by
  intro k
  obtain ⟨i,_,h⟩ := Finset.exists_max_image (Finset.univ : Finset V)
    (fun j => x j - y j) ⟨k,Finset.mem_univ _⟩
  have hsum : (∑ j, g i j * (y i-y j)) ≤ ∑ j, g i j * (x i-x j) := by
    apply Finset.sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (sign i j)
    linarith [h j hj]
  have hrow := order i
  unfold row at hrow
  have hi := le_of_mul_le_mul_left (show s i * x i ≤ s i * y i by linarith) (pos i)
  linarith [h k (Finset.mem_univ _)]

/-- Dominating both signs of a forcing at each cell controls the solution
even for spatially nonuniform row sums. -/
theorem propagate (s : V → ℝ) (g : V → V → ℝ) (e bound : V → ℝ)
    (pos : ∀ i, 0 < s i) (sign : ∀ i j, 0 ≤ g i j)
    (rhs : ∀ i, |row s g e i| ≤ row s g bound i) : ∀ i, |e i| ≤ bound i := by
  have hi := comparison s g e bound pos sign fun i => (le_abs_self _).trans (rhs i)
  have lo := comparison s g (fun i => -e i) bound pos sign (by
    intro i
    have neg : row s g (fun j => -e j) i = -row s g e i := by
      simp only [row, neg_add, ← Finset.sum_neg_distrib]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro j _
        ring
    rw [neg]
    exact (neg_le_abs _).trans (rhs i))
  exact fun i => abs_le.mpr ⟨neg_le.mp (lo i),hi i⟩

/-- Propagate the incoming error through any number of implicit steps.
The majorant may use a different forcing at every time and cell. -/
theorem time_steps (s m r d e b : ℕ → V → ℝ) (g : ℕ → V → V → ℝ)
    (pos : ∀ t i, 0 < s t i) (sign : ∀ t i j, 0 ≤ g t i j)
    (mass : ∀ t i, 0 ≤ m t i) (init : ∀ i, |e 0 i| ≤ b 0 i)
    (equation : ∀ t i, row (s t) (g t) (e (t+1)) i = m t i * e t i + r t i)
    (budget : ∀ t i, m t i * b t i + d t i ≤ row (s t) (g t) (b (t+1)) i)
    (err : ∀ t i, |r t i| ≤ d t i) :
    ∀ t i, |e t i| ≤ b t i := by
  intro t
  induction t with
  | zero => exact init
  | succ t ih =>
    apply propagate _ _ _ _ (pos t) (sign t)
    intro i
    rw [equation]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_nonneg (mass t i)]
    exact (add_le_add (mul_le_mul_of_nonneg_left (ih i) (mass t i)) (err t i)).trans
      (budget t i)

/-- Covers positive interpolation followed by a weighted spatial mean. -/
theorem observation (e bound w : V → ℝ)
    (pos : ∀ i, 0 ≤ w i) (each : ∀ i, |e i| ≤ bound i) :
    |∑ i, w i * e i| ≤ ∑ i, w i * bound i := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_nonneg (pos i)]
  exact mul_le_mul_of_nonneg_left (each i) (pos i)

end GeoLean.Geochemistry.ReactiveTransport.TransportError
