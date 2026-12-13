import GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Magnesium limitation of carbonate replacement

Reduced throughflow control for the early-burial profiles. During each
interval temperature, specific reactivity and fresh inflow are prescribed.
An uncapped trajectory is clipped at exhaustion of the initial calcite.
All error bounds in this file refer to mathematical real arithmetic.
-/

namespace GeoLean.Geochemistry.ReactiveTransport.MagnesiumSupply

open Set

noncomputable def lower (cap a feed dt x : ℝ) : ℝ :=
  min cap (x + min (a*x) feed * dt)

noncomputable def upper (cap a feed dt x : ℝ) : ℝ :=
  min cap (min (x * Real.exp (a*dt)) (x + feed * dt))

/-- One step of the exact rate law is enclosed by the increasing-rate
Euler step and the smaller of two unlimited-growth solutions. -/
theorem rate_bounds (y : ℝ → ℝ) {a feed dt : ℝ}
    (ha : 0 ≤ a) (hf : 0 ≤ feed) (ht : 0 ≤ dt)
    (positive : ∀ s ∈ Icc 0 dt, 0 ≤ y s)
    (cont : ContinuousOn y (Icc 0 dt))
    (law : ∀ s ∈ Ioo 0 dt, HasDerivAt y (min (a * y s) feed) s) :
    y 0 + min (a * y 0) feed * dt ≤ y dt ∧
    y dt ≤ min (y 0 * Real.exp (a * dt)) (y 0 + feed * dt) := by
  have h₀ : (0 : ℝ) ∈ Icc 0 dt := ⟨le_rfl,ht⟩
  have h₁ : dt ∈ Icc 0 dt := ⟨ht,le_rfl⟩
  have der (s) (hs : s ∈ interior (Icc 0 dt)) :=
    law s (by rwa [interior_Icc] at hs)
  have mon : MonotoneOn y (Icc 0 dt) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 dt) cont
      (fun s hs => (der s hs).hasDerivWithinAt)
      (fun s hs => le_min (mul_nonneg ha (positive s (interior_subset hs))) hf)
  have lin (b : ℝ) (hb : ∀ s ∈ interior (Icc 0 dt), b ≤ min (a*y s) feed) :
      y 0 + b * dt ≤ y dt := by
    have inc : MonotoneOn (fun s => y s - b*s) (Icc 0 dt) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 dt)
        (cont.sub (continuous_const.mul continuous_id).continuousOn)
        (fun s hs => ((der s hs).sub ((hasDerivAt_id' s).const_mul b)).hasDerivWithinAt)
        (fun s hs => by simpa using sub_nonneg.mpr (hb s hs))
    have h := inc h₀ h₁ ht
    dsimp at h
    linarith
  refine ⟨lin _ (fun s hs => min_le_min
    (mul_le_mul_of_nonneg_left (mon h₀ (interior_subset hs) (interior_subset hs).1) ha)
    le_rfl), le_min ?_ ?_⟩
  · have dec : AntitoneOn (fun s => Real.exp (-(a*s)) * y s) (Icc 0 dt) := by
      apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 dt)
        ((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn.mul cont)
        (fun s hs => ((((hasDerivAt_id' s).const_mul a).neg.exp).mul
          (der s hs)).hasDerivWithinAt)
      intro s _
      dsimp
      linarith only [mul_le_mul_of_nonneg_left (min_le_left (a*y s) feed)
        (Real.exp_pos (-(a*s))).le]
    have h := dec h₀ h₁ ht
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg,
      inv_mul_eq_div] at h
    exact (div_le_iff₀ (Real.exp_pos _)).mp h
  · have dec : AntitoneOn (fun s => y s - feed*s) (Icc 0 dt) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 dt)
        (cont.sub (continuous_const.mul continuous_id).continuousOn)
        (fun s hs => ((der s hs).sub ((hasDerivAt_id' s).const_mul feed)).hasDerivWithinAt)
        (fun s _ => by simp)
    have h := dec h₀ h₁ ht
    dsimp at h
    linarith

/-- Repeat the certified enclosure on a variable time grid, restarting
the uncapped ODE from the retained, capped stock on each interval. -/
theorem trajectory_bounds (y : ℕ → ℝ → ℝ) (dt lo hi : ℕ → ℝ)
    {a feed cap : ℝ} (ha : 0 ≤ a) (hf : 0 ≤ feed)
    (init : lo 0 ≤ y 0 0 ∧ y 0 0 ≤ hi 0) (n : ℕ)
    (step : ∀ i < n, 0 ≤ dt i)
    (positive : ∀ i < n, ∀ s ∈ Icc 0 (dt i), 0 ≤ y i s)
    (cont : ∀ i < n, ContinuousOn (y i) (Icc 0 (dt i)))
    (law : ∀ i < n, ∀ s ∈ Ioo 0 (dt i), HasDerivAt (y i) (min (a * y i s) feed) s)
    (clip : ∀ i < n, y (i+1) 0 = min cap (y i (dt i)))
    (low : ∀ i < n, lo (i+1) = lower cap a feed (dt i) (lo i))
    (high : ∀ i < n, hi (i+1) = upper cap a feed (dt i) (hi i)) :
    lo n ≤ y n 0 ∧ y n 0 ≤ hi n := by
  induction n with
  | zero => exact init
  | succ n ih =>
    have bound := ih (fun i h => step i (by omega)) (fun i h => positive i (by omega))
      (fun i h => cont i (by omega)) (fun i h => law i (by omega))
      (fun i h => clip i (by omega)) (fun i h => low i (by omega))
      (fun i h => high i (by omega))
    have hn := Nat.lt_succ_self n
    have h := rate_bounds (y n) ha hf (step n hn) (positive n hn) (cont n hn) (law n hn)
    rw [low n hn, high n hn, clip n hn]
    exact ⟨min_le_min le_rfl ((add_le_add bound.1 (mul_le_mul_of_nonneg_right
      (min_le_min (mul_le_mul_of_nonneg_left bound.1 ha) le_rfl) (step n hn))).trans h.1),
      min_le_min le_rfl (h.2.trans (min_le_min
        (mul_le_mul_of_nonneg_right bound.2 (Real.exp_pos _).le)
        (add_le_add_right bound.2 _)))⟩

/-- Convert extent bounds to the reported dolomite fraction of the
solid. Each remaining mole of capacity corresponds to two calcites. -/
noncomputable def solid (cap x : ℝ) : ℝ :=
  x*64.34 / (x*64.34 + 2*(cap-x)*36.93)

theorem solid_monotone {cap : ℝ} (hc : 0 < cap) :
    MonotoneOn (solid cap) (Icc 0 cap) := by
  intro x hx y hy h
  have pos (z : ℝ) (hz : z ∈ Icc 0 cap) :
      0 < z*64.34 + 2*(cap-z)*36.93 := by linarith [hz.2]
  unfold solid
  rw [div_le_div_iff₀ (pos x hx) (pos y hy)]
  nlinarith only [mul_le_mul_of_nonneg_left h hc.le]

/-- The 15 Myr constant-feed reconstruction predicts more cells above
one half than the figure. Allow rearrangement of cells. Every excess
requires at least one disagreement on the common set of readable cells. -/
theorem threshold_misses {ι : Type*} [DecidableEq ι] (predicted observed : Finset ι)
    (hp : predicted.card = 2857) (ho : observed.card = 1153) :
    1704 ≤ (predicted \ observed).card := by
  classical
  have h : predicted.card ≤ (predicted \ observed).card + observed.card :=
    Finset.card_le_card_sdiff_add_card
  omega

/-- At h=0.4173 per m³ of bulk, before crediting initial Mg, the
45 mol/m³ net removal convention of the reconstruction implies over
173.56 m³ of throughflow at full replacement. The cellwise residuals
bound the additional uncertainty in this whole-domain inference. -/
theorem throughflow {Cell Edge : Type} [Fintype Cell] [Fintype Edge] [DecidableEq Cell]
    (b : CarbonateDiagenesis.Budget Cell Edge) (extent : Cell → ℚ) (water : ℚ)
    (left : ∀ i, 0 ≤ b.final i) (loss : ∀ i, 0 ≤ b.discharge i)
    (Mg : ∀ i, extent i ≤ b.consumed i)
    (init : (∑ i, b.initial i) = 0)
    (input : (∑ i, b.feed i) = 45 * water)
    (full : 73.86 * (∑ i, extent i) = 1000000 * (1 - 0.4173) * 0.99) :
    173.56 < water + (∑ i, b.error i) / 45 := by
  linarith [b.replacement_limit extent left loss Mg]

end GeoLean.Geochemistry.ReactiveTransport.MagnesiumSupply
