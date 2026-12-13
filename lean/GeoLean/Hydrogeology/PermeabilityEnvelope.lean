import GeoLean.Hydrogeology.ConductanceBounds

/-! # Bounds under incomplete permeability information

Use the same prescribed pressures on the same terminals throughout.
No particular interior arrangement or distribution of facies is required. -/
namespace GeoLean.Hydrogeology.PermeabilityEnvelope

open GeoLean.Continuum.OrientedMeshConservation
open GeoLean.Hydrogeology.ConductanceBounds
open GeoLean.Geochemistry.ReactiveTransport.ReservoirFlux

/-- At a material interface of two equal half-cells, continuity of
normal discharge eliminates the unknown interface pressure. The common
area, full spacing and viscosity factor is absorbed in k and l. -/
theorem interface_flux {k l a b u q : ℚ} (hk : 0 < k) (hl : 0 < l)
    (left : q = 2*k*(a-u)) (right : q = 2*l*(u-b)) :
    q = (2*k*l/(k+l))*(a-b) := by
  have h : 0 < k + l := by linarith
  field_simp
  linear_combination l * left + k * right

theorem harmonic_monotone {k l K L : ℚ} (hk : 0 < k) (hl : 0 < l)
    (h₁ : k ≤ K) (h₂ : l ≤ L) :
    2*k*l/(k+l) ≤ 2*K*L/(K+L) := by
  have h : 0 < k + l := by linarith
  have H : 0 < K + L := by linarith
  rw [div_le_div_iff₀ h H]
  have hk' := hk.trans_le h₁
  have hl' := hl.trans_le h₂
  linarith only [mul_nonneg (mul_pos hk hk').le (sub_nonneg.mpr h₂),
    mul_nonneg (mul_pos hl hl').le (sub_nonneg.mpr h₁)]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Ordering every face orders the boundary powers, even though neither
individual pressures nor individual velocities need be ordered. w is
any common extension of the terminal pressures to the free cells. -/
theorem power_monotone (m : Mesh V E) (g G : E → ℚ) (p P w : V → ℚ) (q Q : E → ℚ)
    (pos : ∀ e, 0 < g e) (ord : ∀ e, g e ≤ G e)
    (law : ∀ e, q e = g e * (p (m.tail e) - p (m.head e)))
    (Law : ∀ e, Q e = G e * (P (m.tail e) - P (m.head e)))
    (bc : ∀ i, (p i = w i ∧ P i = w i) ∨
       (outgoing m q i = incoming m q i ∧ outgoing m Q i = incoming m Q i)) :
    power m w q ≤ power m w Q := by
  have admissible (i : V) : p i = P i ∨
      (outgoing m q i = incoming m q i ∧ outgoing m q i = incoming m q i) := by
    rcases bc i with h|h
    · exact Or.inl (h.1.trans h.2.symm)
    · exact Or.inr ⟨h.1,h.1⟩
  have low : power m w q = power m P q := by
    apply Finset.sum_congr rfl
    intro i _
    rcases bc i with h|h
    · rw [h.2]
    · simp [h.1]
  have high : power m w Q = power m P Q := by
    apply Finset.sum_congr rfl
    intro i _
    rcases bc i with h|h
    · rw [h.2]
    · simp [h.2]
  rw [low,high]
  apply (enclosure m g p P q q pos law admissible).2.trans
  rw [power, weighted_export]
  apply Finset.sum_le_sum
  intro e _
  rw [Law, mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (ord e) (sq_nonneg _)

end GeoLean.Hydrogeology.PermeabilityEnvelope
