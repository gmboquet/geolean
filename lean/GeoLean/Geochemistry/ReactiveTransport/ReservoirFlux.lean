import GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis
import GeoLean.Hydrogeology.CarbonateConnectivity

/-! # From cell balances to reservoir diagnostics

Signed transfers on oriented faces count each interior interface once.
Boundary faces are accumulated separately by cell. Use extensive units,
including cell area and the specified time unit, throughout.
-/

namespace GeoLean.Geochemistry.ReactiveTransport.ReservoirFlux

open GeoLean.Continuum.OrientedMeshConservation
open GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis
open GeoLean.Hydrogeology.CarbonateConnectivity

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- Summation by parts for an arbitrary test field. In particular, for
a rock mask the RHS counts crossings, including internal rock interfaces.
Constant tests recover exact global cancellation. -/
theorem weighted_export (m : Mesh V E) (q : E → ℚ) (w : V → ℚ) :
    ∑ i, w i * (outgoing m q i - incoming m q i) =
    ∑ e, q e * (w (m.tail e) - w (m.head e)) := by
  simp only [outgoing, incoming, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun i e =>
    w i * if m.head e = i then q e else 0)]
  simp [mul_ite, mul_comm]

/-- For the Fig. 12 pressure test, local continuity with two prescribed
terminal fluxes implies the weak law used in the path and cut comparison. -/
theorem darcy_weak (m : Mesh V E) (g : E → ℚ) (p : V → ℚ) (s t : V)
    (flux : ℚ) (q : E → ℚ)
    (darcy : ∀ e, q e = g e * (p (m.tail e) - p (m.head e)))
    (balance : ∀ i, outgoing m q i - incoming m q i =
      (if s = i then flux else 0) - (if t = i then flux else 0)) (v : V → ℚ) :
    ∑ e, g e * (p (m.tail e) - p (m.head e)) * (v (m.tail e) - v (m.head e)) =
      flux * (v s - v t) := by
  simp_rw [← darcy]
  rw [← weighted_export]
  simp [balance, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_comm]

theorem darcy_trial (m : Mesh V E) (g : E → ℚ) (p u : V → ℚ) (s t : V)
    (flux : ℚ) (q : E → ℚ) (positive : ∀ e, 0 ≤ g e)
    (ps : p s = 1) (pt : p t = 0) (us : u s = 1) (ut : u t = 0)
    (darcy : ∀ e, q e = g e * (p (m.tail e) - p (m.head e)))
    (balance : ∀ i, outgoing m q i - incoming m q i =
      (if s = i then flux else 0) - (if t = i then flux else 0)) :
    flux ≤ ∑ e, g e * (u (m.tail e) - u (m.head e))^2 :=
  trial_cut_bound Finset.univ m.tail m.head g (fun e _ => positive e)
    p u s t flux ps pt us ut (darcy_weak m g p s t flux q darcy balance)

/-- In a steady 15 km section with 1 m strike and 100 mW/m² basal
heating, the sum of absolute cell residuals controls total external
heat, including transport at the open boundary. No isothermal condition
is imposed on the insulating side. -/
theorem heat_export (m : Mesh V E) (heat : E → ℚ) (out base err : V → ℚ)
    (bottom : ∑ i, base i = 0.100 * 15000)
    (law : ∀ i, outgoing m heat i - incoming m heat i + out i - base i = err i)
    (tol : (∑ i, |err i|) / 1500 ≤ 1 / 10000000) :
    |(∑ i, out i) - 1500| ≤ 0.00015 := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => law i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, total_incoming,
    total_outgoing, bottom] at h
  have id : (∑ i, out i) - 1500 = ∑ i, err i := by linarith
  rw [id]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by linarith)

/-- The residual term in the simulated carbonate uptake vanishes only
when water is conserved. The donor temperature can be upwind or a
boundary value. Fluxes are positive outward, in m³ per unit time. -/
theorem corrected_uptake {F : Type*} (faces : Finset F) (q t : F → ℚ)
    (c ref : ℚ) :
    0.001 * ∑ i ∈ faces, q i * (t i - ref) =
    -1000 * (∑ i ∈ faces, q i * (c - 0.000001 * t i)) +
      1000 * (c - 0.000001 * ref) * (∑ i ∈ faces, q i) := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

/-- Sum the same uptake on a carbonate subdomain. With w the cell mask,
the test must retain flux across a seal or substratum, and not count
internal transfers twice. adv is donor temperature times discharge. -/
theorem carbonate_section (m : Mesh V E) (adv : E → ℚ)
    (w external T waterErr uptake : V → ℚ)
    (law : ∀ i, uptake i = 0.001 * (outgoing m adv i - incoming m adv i +
      external i - T i * waterErr i)) :
    ∑ i, w i * uptake i = 0.001 *
      ((∑ e, adv e * (w (m.tail e) - w (m.head e))) +
        ∑ i, w i * (external i - T i * waterErr i)) := by
  rw [← weighted_export, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [law]
  ring

/-- Deep A7 marker, using rational outward endpoints of the two pixel
windows in the field replay. The tested transfer also permits a tenfold
permeability increase. The log uses mD. -/
theorem a7_transfer {p a b logK obs : ℚ}
    (porosity : 0 ≤ p ∧ p ≤ 113/1500) (reading : 184/75 ≤ obs)
    (facies : (a = 10 ∧ b = -5) ∨ (a = 12.3 ∧ b = -3.5) ∨
      (a = 9.5 ∧ b = -3.8) ∨ (a = 9 ∧ b = -5.5))
    (horizontal : logK ≤ a * p + b + 3) :
    15401/15000 ≤ obs - (logK+1) := by
  linarith [atlantic_log_bound porosity.1 facies horizontal, porosity.2]

end GeoLean.Geochemistry.ReactiveTransport.ReservoirFlux
