import GeoLean.Continuum.TimeIntegratedInventoryBalance
import GeoLean.Geochemistry.ReactiveTransport.ReservoirFlux

/-! # Reactive transport with changing pore volume

Use integrated volumes and amounts over one time interval. Each interior
face points from donor to receiver for this step. External inflow can have
its own prescribed composition. A positive reaction extent uses one mole
of the dissolved component and opens α volume units per mole. -/

namespace GeoLean.Geochemistry.ReactiveTransport.EvolvingPoreVolume

open GeoLean.Continuum.OrientedMeshConservation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- A rigid matrix and replacement of two calcites by one dolomite. -/
theorem pore_change {bulk vC vD p p' c n x : K}
    (before : p + vC*c + vD*n = bulk)
    (after : p' + vC*(c-2*x) + vD*(n+x) = bulk) :
    p' - p = (2*vC-vD)*x := by
  linarith

/-- D is old water volume plus all incoming water. R is old dissolved
amount plus all incoming solute. The two alternatives implement kinetic
and capacity limitation without discarding unused solute. -/
noncomputable def concentration (D R a room : K) : K :=
  max (R/(D+a)) ((R-room)/D)

theorem implicit_balance {D R a room : K} (hd : 0 < D) (ha : 0 ≤ a) :
    D * concentration D R a room + min room (a * concentration D R a room) = R := by
  have h : 0 < D+a := by linarith
  unfold concentration
  rcases le_total ((R-room)/D) (R/(D+a)) with u|u
  · rw [max_eq_left u]
    have v := (div_le_iff₀ hd).mp u
    have w := div_mul_cancel₀ R h.ne'
    rw [min_eq_right (show a * (R/(D+a)) ≤ room by nlinarith)]
    nlinarith
  · rw [max_eq_right u]
    have v := (div_le_iff₀ h).mp u
    have w := div_mul_cancel₀ (R-room) hd.ne'
    rw [min_eq_left (show room ≤ a * ((R-room)/D) by nlinarith)]
    nlinarith

/-- This residual bound also proves uniqueness for fixed donors. -/
theorem residual_to_concentration {D R a room y : K} (hd : 0 < D) (ha : 0 ≤ a) :
    D * |y - concentration D R a room| ≤ |D*y + min room (a*y) - R| := by
  have h := implicit_balance (R := R) (room := room) hd ha
  rcases le_total y (concentration D R a room) with u|u
  · rw [abs_of_nonpos (sub_nonpos.mpr u)]
    linarith [min_le_min (le_refl room) (mul_le_mul_of_nonneg_left u ha),
      neg_le_abs (D*y + min room (a*y) - R)]
  · rw [abs_of_nonneg (sub_nonneg.mpr u)]
    linarith [min_le_min (le_refl room) (mul_le_mul_of_nonneg_left u ha),
      le_abs_self (D*y + min room (a*y) - R)]

theorem concentration_bounds {D R a room feed : K} (hd : 0 < D) (ha : 0 ≤ a)
    (hc : 0 ≤ room) (hf : 0 ≤ feed) (hr : 0 ≤ R) (hm : R ≤ D*feed) :
    0 ≤ concentration D R a room ∧ concentration D R a room ≤ feed := by
  have h : 0 < D+a := by linarith
  exact ⟨le_max_of_le_left (div_nonneg hr h.le), max_le
    ((div_le_iff₀ h).mpr (by nlinarith)) ((div_le_iff₀ hd).mpr (by nlinarith))⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Expose the error of dropping pore filling in the water equation.
A dissolved nonreacting background is transported with the same water. -/
theorem local_defect (p p' u v inflow outflow donor uptake background : K) :
    p'*(v+background) - p*(u+background) + uptake +
      outflow*(v+background) - (donor+inflow*background) =
    ((p+inflow)*v + uptake - (p*u+donor)) +
      (p'-p+outflow-inflow)*(v+background) := by ring

open GeoLean.Continuum.LocalFieldToBoxBalance
open GeoLean.Continuum.TimeIntegratedInventoryBalance
open MeasureTheory Set

/-- Exact local fields at every time, integrated over one fixed control
volume. The inventory derivative is the integrated storage rate. -/
theorem integrate_box {n : ℕ} (f : ℝ → BoxLaw n) (a b : ℝ) (store : ℝ → ℝ)
    (valid : ∀ t ∈ uIcc a b, (f t).Valid)
    (_fixed : ∀ t ∈ uIcc a b, (f t).lower = (f a).lower ∧ (f t).upper = (f a).upper)
    (deriv : ∀ t ∈ uIcc a b, HasDerivAt store ((f t).storageIntegral) t)
    (rate : IntervalIntegrable (fun t => (f t).storageIntegral) volume a b)
    (flux : IntervalIntegrable (fun t => (f t).boundaryFlux) volume a b)
    (closed : ∀ t ∈ uIcc a b, (f t).sourceIntegral = 0) :
    store b - store a + (∫ t in a..b, (f t).boundaryFlux) = 0 := by
  have balance := time_integrated_inventory_balance a b store
    (fun t => (f t).storageIntegral) (fun t => (f t).boundaryFlux) (fun _ => 0)
    rate flux deriv fun t ht => ((f t).exact_balance (valid t ht)).trans (closed t ht)
  simpa using balance

/-- Apply integrate_box to water and to dissolved plus solid inventory.
Here y is the exact final pore average. F and J are the two integrated
outward fluxes. The error budget includes water flux, solute flux and
reaction quadrature. Incoming concentrations can themselves be approximate.
The starting inventory is shared. -/
theorem step_error {p p' u y x I O S F J a room ew es er : ℝ}
    (hd : 0 < p+I) (ha : 0 ≤ a)
    (water : p'-p+F = 0) (solute : p'*y-p*u+x+J = 0)
    (hw : |O-I-F| ≤ ew) (hs : |O*y-S-J| ≤ es)
    (hr : |min room (a*y)-x| ≤ er) :
    (p+I)*|y-concentration (p+I) (p*u+S) a room| ≤ es+er+ew*|y| := by
  apply (residual_to_concentration hd ha).trans
  rw [show (p+I)*y + min room (a*y) - (p*u+S) =
      (O*y-S-J) + (min room (a*y)-x) - (O-I-F)*y by
        linear_combination solute - y * water]
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hs hr)) ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

/-- With no net external supply, positive-volume replacement cannot have
positive total extent in a rigid saturated incompressible domain. -/
theorem net_filling (m : Mesh V E) (q : E → ℚ) (x external : V → ℚ) (α : ℚ)
    (balance : ∀ i, α*x i + outgoing m q i - incoming m q i = external i) :
    α*(∑ i, x i) = ∑ i, external i := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => balance i)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, total_incoming,
    total_outgoing, ← Finset.mul_sum] at h
  linarith

/-- From the capped donor solve and water continuity to global dissolved
plus solid inventory. The exterior solute data S and u exclude the uniform
background B. Outflow uses the updated cell value v. -/
theorem inventory (m : Mesh V E) (q : E → ℚ) (p p' u v a room I O S : V → ℚ) (B : ℚ)
    (hp : ∀ i, 0 < p i + incoming m q i + I i) (ha : ∀ i, 0 ≤ a i)
    (water : ∀ i, p' i + outgoing m q i + O i = p i + incoming m q i + I i)
    (update : ∀ i, v i = concentration (p i + incoming m q i + I i)
      (p i*u i + incoming m (fun e => q e*v (m.tail e)) i + S i) (a i) (room i)) :
    (∑ i, (p' i*(v i+B) + min (room i) (a i*v i) + O i*(v i+B))) =
      ∑ i, (p i*(u i+B) + S i + I i*B) := by
  let adv := fun e => q e * v (m.tail e)
  have each (i : V) : outgoing m adv i = outgoing m q i * v i := by
    unfold outgoing
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : m.tail e = i <;> simp [adv,h]
  have cell (i : V) :
      p' i*(v i+B) + min (room i) (a i*v i) + O i*(v i+B) =
      p i*(u i+B) + S i + I i*B + (incoming m adv i - outgoing m adv i) +
        (incoming m q i - outgoing m q i)*B := by
    have h := implicit_balance (R := p i*u i + incoming m adv i + S i)
      (room := room i) (hp i) (ha i)
    rw [← update i] at h
    rw [each]
    linear_combination h + (v i+B) * water i
  simp_rw [cell]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    internal_flux_cancels, internal_flux_cancels]
  ring

/-- Necessary condition for reproducing a mineral inventory. Take
the minimum extra demand after giving full credit to initial dissolved
inventory in the crop. The rest of the domain can contribute at most
outside, and the observed flow history has an upper bound on recharge.
The assay comparison gets its own allowance for inventory error. -/
theorem supply_shortfall {required outside feed recharge imported exported
    retained achieved discrepancy : ℝ}
    (cap : imported ≤ feed*recharge) (loss : 0 ≤ exported)
    (mobile : 0 ≤ retained)
    (balance : achieved + retained + exported ≤ outside + imported)
    (gap : required - outside - feed*recharge ≥ discrepancy) :
    discrepancy ≤ |required - achieved| := by
  exact le_trans (by linarith) (le_abs_self _)

/-- Conservative rounded inputs for the seven finite-volume histories.
Per metre of strike, even the greatest recharge and 100% retention of
54 mol/m³ leave more than 77 billion moles unaccounted for. -/
theorem section_shortfall {required outside recharge imported exported retained achieved : ℝ}
    (demand : 175660000000 ≤ required) (external : outside ≤ 447000000)
    (flow : recharge ≤ 1810000000) (cap : imported ≤ 54*recharge)
    (loss : 0 ≤ exported) (mobile : 0 ≤ retained)
    (balance : achieved + retained + exported ≤ outside + imported) :
    77000000000 ≤ |required - achieved| :=
  supply_shortfall cap loss mobile balance (by linarith)

end GeoLean.Geochemistry.ReactiveTransport.EvolvingPoreVolume
