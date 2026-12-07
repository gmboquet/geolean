import Mathlib.Data.Rat.Defs
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Exact discrete conservation for a linear-reservoir cascade.

Nash's single-reservoir field balance is `dS/dt = i - Q`, with `S = k Q`.
The explicit block update used in the Earth Challenge host witness is
`S' = (1 - dt/k) S + dt i`. Each reservoir receives the *old* outflow of
its predecessor. The terminal outflow is integrated as `dt * Q_last`.

These theorems concern the finite rational update only. They do not prove
the continuous-time gamma response, field observations, or empirical fit.
-/

namespace GeoLean.Hydrology

def cascadeStep (k dt inflow : ℚ) : List ℚ → List ℚ × ℚ
  | [] => ([], inflow)
  | storage :: tail =>
      let q := storage / k
      let downstream := cascadeStep k dt q tail
      (((1 - dt / k) * storage + dt * inflow) :: downstream.1, downstream.2)

theorem cascadeStep_length (k dt inflow : ℚ) (state : List ℚ) :
    (cascadeStep k dt inflow state).1.length = state.length := by
  induction state generalizing inflow with
  | nil => simp [cascadeStep]
  | cons storage tail ih =>
      simp only [cascadeStep, List.length_cons]
      exact congrArg Nat.succ (ih (storage / k))

theorem cascadeStep_mass_balance (k dt inflow : ℚ) (state : List ℚ)
    (_hk : k ≠ 0) :
    (cascadeStep k dt inflow state).1.sum +
      dt * (cascadeStep k dt inflow state).2 =
      state.sum + dt * inflow := by
  induction state generalizing inflow with
  | nil => simp [cascadeStep]
  | cons storage tail ih =>
      have downstream := ih (storage / k)
      change ((1 - dt / k) * storage + dt * inflow) +
          (cascadeStep k dt (storage / k) tail).1.sum +
          dt * (cascadeStep k dt (storage / k) tail).2 =
          storage + tail.sum + dt * inflow
      calc
        ((1 - dt / k) * storage + dt * inflow) +
            (cascadeStep k dt (storage / k) tail).1.sum +
            dt * (cascadeStep k dt (storage / k) tail).2 =
            ((1 - dt / k) * storage + dt * inflow) +
              ((cascadeStep k dt (storage / k) tail).1.sum +
                dt * (cascadeStep k dt (storage / k) tail).2) := by ring
        _ = ((1 - dt / k) * storage + dt * inflow) +
              (tail.sum + dt * (storage / k)) := by rw [downstream]
        _ = storage + tail.sum + dt * inflow := by ring

theorem cascadeStep_nonnegative (k dt inflow : ℚ) (state : List ℚ)
    (hk : 0 < k) (hdt : 0 ≤ dt) (hstable : dt ≤ k)
    (hin : 0 ≤ inflow) (hstate : ∀ s ∈ state, 0 ≤ s) :
    (∀ s ∈ (cascadeStep k dt inflow state).1, 0 ≤ s) ∧
      0 ≤ (cascadeStep k dt inflow state).2 := by
  induction state generalizing inflow with
  | nil => simpa [cascadeStep] using hin
  | cons storage tail ih =>
      have hs : 0 ≤ storage := hstate storage (by simp)
      have htail : ∀ s ∈ tail, 0 ≤ s := by
        intro s hmem
        exact hstate s (by simp [hmem])
      have hq : 0 ≤ storage / k := div_nonneg hs (le_of_lt hk)
      obtain ⟨hdown, hout⟩ := ih (storage / k) hq htail
      have hr : 0 ≤ 1 - dt / k := by
        have : dt / k ≤ 1 := (div_le_iff₀ hk).2 (by simpa using hstable)
        linarith
      constructor
      · intro s hmem
        simp only [cascadeStep, List.mem_cons] at hmem
        rcases hmem with hhead | htailmem
        · subst s
          exact add_nonneg (mul_nonneg hr hs) (mul_nonneg hdt hin)
        · exact hdown s htailmem
      · simpa only [cascadeStep] using hout

def cascadeRun (k dt : ℚ) (state : List ℚ) : List ℚ → List ℚ × ℚ
  | [] => (state, 0)
  | inflow :: inputs =>
      let first := cascadeStep k dt inflow state
      let rest := cascadeRun k dt first.1 inputs
      (rest.1, first.2 + rest.2)

theorem cascadeRun_mass_balance (k dt : ℚ) (state inputs : List ℚ)
    (hk : k ≠ 0) :
    (cascadeRun k dt state inputs).1.sum +
      dt * (cascadeRun k dt state inputs).2 =
      state.sum + dt * inputs.sum := by
  induction inputs generalizing state with
  | nil => simp [cascadeRun]
  | cons inflow inputs ih =>
      have first := cascadeStep_mass_balance k dt inflow state hk
      have rest := ih (cascadeStep k dt inflow state).1
      change (cascadeRun k dt (cascadeStep k dt inflow state).1 inputs).1.sum +
          dt * ((cascadeStep k dt inflow state).2 +
            (cascadeRun k dt (cascadeStep k dt inflow state).1 inputs).2) =
          state.sum + dt * (inflow + inputs.sum)
      calc
        (cascadeRun k dt (cascadeStep k dt inflow state).1 inputs).1.sum +
            dt * ((cascadeStep k dt inflow state).2 +
              (cascadeRun k dt (cascadeStep k dt inflow state).1 inputs).2) =
            ((cascadeRun k dt (cascadeStep k dt inflow state).1 inputs).1.sum +
              dt * (cascadeRun k dt (cascadeStep k dt inflow state).1 inputs).2) +
              dt * (cascadeStep k dt inflow state).2 := by ring
        _ = ((cascadeStep k dt inflow state).1.sum + dt * inputs.sum) +
              dt * (cascadeStep k dt inflow state).2 := by rw [rest]
        _ = ((cascadeStep k dt inflow state).1.sum +
              dt * (cascadeStep k dt inflow state).2) + dt * inputs.sum := by ring
        _ = (state.sum + dt * inflow) + dt * inputs.sum := by rw [first]
        _ = state.sum + dt * (inflow + inputs.sum) := by ring

theorem cascadeRun_nonnegative (k dt : ℚ) (state inputs : List ℚ)
    (hk : 0 < k) (hdt : 0 ≤ dt) (hstable : dt ≤ k)
    (hstate : ∀ s ∈ state, 0 ≤ s)
    (hinputs : ∀ i ∈ inputs, 0 ≤ i) :
    (∀ s ∈ (cascadeRun k dt state inputs).1, 0 ≤ s) ∧
      0 ≤ (cascadeRun k dt state inputs).2 := by
  induction inputs generalizing state with
  | nil => simpa [cascadeRun] using hstate
  | cons inflow inputs ih =>
      have hin : 0 ≤ inflow := hinputs inflow (by simp)
      have htail : ∀ i ∈ inputs, 0 ≤ i := by
        intro i hi
        exact hinputs i (by simp [hi])
      have first := cascadeStep_nonnegative k dt inflow state hk hdt hstable hin hstate
      have rest := ih (cascadeStep k dt inflow state).1 first.1 htail
      constructor
      · simpa only [cascadeRun] using rest.1
      · change 0 ≤ (cascadeStep k dt inflow state).2 +
          (cascadeRun k dt (cascadeStep k dt inflow state).1 inputs).2
        exact add_nonneg first.2 rest.2

end GeoLean.Hydrology

#print axioms GeoLean.Hydrology.cascadeStep_mass_balance
#print axioms GeoLean.Hydrology.cascadeStep_nonnegative
#print axioms GeoLean.Hydrology.cascadeRun_mass_balance
#print axioms GeoLean.Hydrology.cascadeRun_nonnegative
