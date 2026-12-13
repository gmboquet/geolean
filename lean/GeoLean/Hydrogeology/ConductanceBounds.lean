import GeoLean.Geochemistry.ReactiveTransport.ReservoirFlux

/-! # Enclosing steady Darcy conductance

For positive conductances, any feasible flow and trial pressure yield a
two-sided bound. At a unit pressure drop the boundary power is total
inflow through the high terminals. Either terminal can be a set of cells.
All quantities, including rounded witnesses, are rational.
-/

namespace GeoLean.Hydrogeology.ConductanceBounds

open GeoLean.Continuum.OrientedMeshConservation
open GeoLean.Geochemistry.ReactiveTransport.ReservoirFlux

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def power (m : Mesh V E) (w : V → ℚ) (q : E → ℚ) : ℚ :=
  ∑ i, w i * (outgoing m q i - incoming m q i)

/-- A flow need only balance where the trial and exact pressures can differ.
The gap at each face is a square divided by its positive conductance. -/
theorem dual_bound (m : Mesh V E) (g : E → ℚ) (p w : V → ℚ) (r : E → ℚ)
    (pos : ∀ e, 0 < g e)
    (feasible : ∀ i, p i = w i ∨ outgoing m r i = incoming m r i) :
    2 * power m w r - ∑ e, (r e)^2 / g e ≤
      ∑ e, g e * (p (m.tail e) - p (m.head e))^2 := by
  have same : power m w r = power m p r := by
    apply Finset.sum_congr rfl
    intro i _
    rcases feasible i with h|h <;> simp [h]
  rw [same, power, weighted_export, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro e _
  have h := pos e
  field_simp
  nlinarith [sq_nonneg (r e - g e * (p (m.tail e) - p (m.head e)))]

/-- Cell conservation and Darcy's law suffice for both bounds. The
alternative flow need not satisfy Darcy's law. -/
theorem enclosure (m : Mesh V E) (g : E → ℚ) (p w : V → ℚ) (q r : E → ℚ)
    (pos : ∀ e, 0 < g e)
    (law : ∀ e, q e = g e * (p (m.tail e) - p (m.head e)))
    (bc : ∀ i, p i = w i ∨
      (outgoing m q i = incoming m q i ∧ outgoing m r i = incoming m r i)) :
    2 * power m w r - (∑ e, (r e)^2 / g e) ≤ power m w q ∧
    power m w q ≤ ∑ e, g e * (w (m.tail e) - w (m.head e))^2 := by
  have same : power m w q = power m p q := by
    apply Finset.sum_congr rfl
    intro i _
    rcases bc i with h|h
    · simp [h]
    · simp [h.1]
  have energy : power m w q = ∑ e, g e * (p (m.tail e) - p (m.head e))^2 := by
    rw [same, power, weighted_export]
    apply Finset.sum_congr rfl
    intro e _
    rw [law]
    ring
  constructor
  · rw [energy]
    exact dual_bound m g p w r pos fun i => (bc i).imp_right And.right
  · have cost : (∑ e, (q e)^2 / g e) = power m w q := by
      rw [energy]
      apply Finset.sum_congr rfl
      intro e _
      rw [law]
      have h := pos e
      field_simp
    have bound := dual_bound m g w w q pos (fun _ => Or.inl rfl)
    rw [cost] at bound
    linarith

end GeoLean.Hydrogeology.ConductanceBounds
