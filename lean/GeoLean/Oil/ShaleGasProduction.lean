import GeoLean.Physics
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! # Shale-gas production, stock balance, and gas–water partitioning -/

namespace GeoLean.Statistics.ProductionForecastConstraints

structure Inventory where
  stock : ℚ
  cumulativeProduction : ℚ
  cumulativeSupply : ℚ

def advance (state : Inventory) (supply production : ℚ) : Inventory :=
  ⟨state.stock + supply - production, state.cumulativeProduction + production,
    state.cumulativeSupply + supply⟩

/-- Nonnegative supplied and produced amounts for a single accounted component.
    All routes out of the selected stock must be included in production here. -/
def AccountingStep (state next : Inventory) : Prop :=
  ∃ supply production : ℚ, 0 ≤ supply ∧ 0 ≤ production ∧
    production ≤ state.stock + supply ∧ next = advance state supply production

/-- Nonnegative terminal stock, monotone cumulative production, and exact
    accounting at every terminal of a finite admissible forecast history. -/
theorem trajectory_conserves {initial terminal : Inventory}
    (trace : GeoLean.Trajectory AccountingStep initial terminal)
    (initialStock : 0 ≤ initial.stock) :
    0 ≤ terminal.stock ∧ initial.cumulativeProduction ≤ terminal.cumulativeProduction ∧
      terminal.stock + (terminal.cumulativeProduction - initial.cumulativeProduction) =
        initial.stock + (terminal.cumulativeSupply - initial.cumulativeSupply) := by
  apply trace.invariant
    (property := fun state => 0 ≤ state.stock ∧
      initial.cumulativeProduction ≤ state.cumulativeProduction ∧
      state.stock + (state.cumulativeProduction - initial.cumulativeProduction) =
        initial.stock + (state.cumulativeSupply - initial.cumulativeSupply))
  · intro current next previous transition
    obtain ⟨supply, production, _, produced, available, rfl⟩ := transition
    obtain ⟨_, monotone, balance⟩ := previous
    simp only [advance]
    exact ⟨by linarith, by linarith, by linarith⟩
  · simpa using initialStock

theorem cumulative_within_supply {initial terminal : Inventory}
    (trace : GeoLean.Trajectory AccountingStep initial terminal)
    (initialStock : 0 ≤ initial.stock) :
    terminal.cumulativeProduction - initial.cumulativeProduction ≤
      initial.stock + (terminal.cumulativeSupply - initial.cumulativeSupply) := by
  obtain ⟨nonnegative, _, balance⟩ := trajectory_conserves trace initialStock
  linarith

#print axioms trajectory_conserves
#print axioms cumulative_within_supply

end GeoLean.Statistics.ProductionForecastConstraints

namespace GeoLean.Statistics.XiaoLearningChecks

/-- The harmonic case of the Arps decline family used for Fayetteville
has decreasing rate for nonnegative time and decline. -/
theorem arps_harmonic_rate_nonincreasing {initial decline first second : ℝ}
    (initialNonnegative : 0 ≤ initial) (declineNonnegative : 0 ≤ decline)
    (firstNonnegative : 0 ≤ first) (timeOrder : first ≤ second) :
    0 ≤ initial / (1 + decline * second) ∧
      initial / (1 + decline * second) ≤ initial / (1 + decline * first) := by
  have firstDenominator : 0 < 1 + decline * first := by positivity
  have order : 1 + decline * first ≤ 1 + decline * second := by
    exact add_le_add_left (mul_le_mul_of_nonneg_left timeOrder declineNonnegative) 1
  exact ⟨div_nonneg initialNonnegative (firstDenominator.trans_le order).le,
    div_le_div_of_nonneg_left initialNonnegative firstDenominator order⟩

end GeoLean.Statistics.XiaoLearningChecks

namespace GeoLean.Statistics.XiaoLearningDerivations

/-- Fayetteville, IPTC 14940, pp. 12–14. Gas in a fixed rock mass resides in
free and adsorbed inventories. On one consistent amount basis the capacity
includes the rock mass. Under an isothermal single-site Langmuir closure,
internal desorption cancels from the control-volume mass balance. The only
external fluxes are net supply and produced gas over the interval. -/
theorem fayetteville_production_from_pressure
    {free₀ free₁ supply production capacity halfPressure p₀ p₁ : ℝ}
    (cap : 0 ≤ capacity) (halfPos : 0 < halfPressure)
    (finalPressure : 0 ≤ p₁) (drawdown : p₁ ≤ p₀)
    (balance : free₁ + capacity * p₁ / (halfPressure + p₁) =
      free₀ + capacity * p₀ / (halfPressure + p₀) + supply - production) :
    let released := capacity * halfPressure * (p₀ - p₁) /
      ((halfPressure + p₀) * (halfPressure + p₁))
    0 ≤ released ∧ production = free₀ - free₁ + supply + released := by
  dsimp only
  have h₁ : 0 < halfPressure + p₁ := by linarith
  have h₀ : 0 < halfPressure + p₀ := by linarith
  have release : capacity * p₀ / (halfPressure + p₀) -
      capacity * p₁ / (halfPressure + p₁) =
      capacity * halfPressure * (p₀ - p₁) /
        ((halfPressure + p₀) * (halfPressure + p₁)) := by
    field_simp [h₀.ne', h₁.ne']
    ring
  exact ⟨div_nonneg (mul_nonneg (mul_nonneg cap halfPos.le) (sub_nonneg.mpr drawdown))
    (mul_pos h₀ h₁).le, by linarith⟩

/-- Marcellus, Eq. (11), Figs. 10–11. On one produced stream, a cap on the
water mole fraction in *gas* bounds vapor moles per mole of dry gas.
Excess recovered water must be liquid. A sub-cap amount admits both a
liquid-only water allocation and a vapor-only allocation. -/
theorem marcellus_phase_identifiability {dry water cap : ℝ}
    (dryPos : 0 < dry) (waterNonneg : 0 ≤ water) (capNonneg : 0 ≤ cap)
    (capLtOne : cap < 1) :
    let feasible := fun vapor liquid : ℝ =>
      0 ≤ vapor ∧ 0 ≤ liquid ∧ vapor + liquid = water ∧ vapor / (dry + vapor) ≤ cap
    (∀ vapor liquid, feasible vapor liquid → water - cap * dry / (1 - cap) ≤ liquid) ∧
    (water ≤ cap * dry / (1 - cap) → feasible water 0 ∧ feasible 0 water) := by
  dsimp only
  have denominator : 0 < 1 - cap := by linarith
  constructor
  · rintro vapor liquid ⟨hv, _, conserved, saturation⟩
    have h := (div_le_iff₀ (by linarith : 0 < dry + vapor)).mp saturation
    have bound : vapor ≤ cap * dry / (1 - cap) :=
      (le_div_iff₀ denominator).mpr (by linarith)
    linarith
  · intro within
    have h := (le_div_iff₀ denominator).mp within
    refine ⟨⟨waterNonneg, le_rfl, add_zero _, ?_⟩,
      ⟨le_rfl, waterNonneg, zero_add _, by simpa using capNonneg⟩⟩
    apply (div_le_iff₀ (by linarith : 0 < dry + water)).mpr
    linarith

/-- Fig. 11 and the §5 pressure scenarios, with printed approximate values
treated as exact inputs for a conditional calculation. Normalize dry gas to
one mole. In year one more than .039 mol must be liquid. In year two both
extreme allocations of the .02 mol water meet the gas saturation cap. -/
theorem marcellus_printed_scenarios :
    (∀ vapor liquid : ℝ, 0 ≤ vapor → 0 ≤ liquid → vapor + liquid = 0.07 →
      vapor / (1 + vapor) ≤ 0.03 → 0.039 < liquid) ∧
    ((0.02 : ℝ) / (1 + 0.02) ≤ 0.04 ∧ (0 : ℝ) / (1 + 0) ≤ 0.04) := by
  constructor
  · intro vapor liquid hv hl balance cap
    have lower := (marcellus_phase_identifiability (dry := 1) (water := 0.07)
      (cap := 0.03) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1
      vapor liquid ⟨hv, hl, balance, cap⟩
    norm_num at lower
    linarith
  · norm_num

#print axioms fayetteville_production_from_pressure
#print axioms marcellus_phase_identifiability
#print axioms marcellus_printed_scenarios

end GeoLean.Statistics.XiaoLearningDerivations

namespace GeoLean.Oil.ShaleGasProduction

/-- Production and supply are amounts per period on the same gas basis.
The condition at time zero is prescribed, and the boundary terms may
include inflow and metered offtake throughout the horizon. -/
theorem balance_to_prefix (stock supply production : ℕ → ℚ)
    (step : ∀ t, stock (t+1) = stock t + supply t - production t) (n : ℕ) :
    stock n + ∑ i ∈ Finset.range n, production i =
      stock 0 + ∑ i ∈ Finset.range n, supply i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, step]
    linarith

/-- An exact criterion for a multi-step predictor with no unaccounted
source. A terminal check alone cannot enforce the intermediate stocks. -/
theorem feasible_prefixes (stock supply production : ℕ → ℚ)
    (step : ∀ t, stock (t+1) = stock t + supply t - production t) (h : ℕ) :
    (∀ n ≤ h, 0 ≤ stock n) ↔
      ∀ n ≤ h, (∑ i ∈ Finset.range n, production i) ≤
        stock 0 + ∑ i ∈ Finset.range n, supply i := by
  constructor <;> intro hyp n hn <;> linarith [balance_to_prefix stock supply production step n, hyp n hn]

/-- First Marcellus year. The smallest rounded reported water ratio
exceeds saturation even at the largest admissible vapor mole fraction. -/
theorem year_one_liquid (water vapor liquid y : ℚ) (waterLo : 0.065 ≤ water)
    (composition : y ≤ 0.035) (bound : vapor * (1-y) ≤ y)
    (gas : 0 ≤ vapor) (split : water = liquid + vapor) :
    0.02873 < liquid := by
  nlinarith [mul_le_mul_of_nonneg_left composition gas]

/-- A shrinking interval need not improve calibration on withheld
producers. At fixed observations coverage is antitone under inclusion. -/
theorem nested_eur_coverage {Well : Type*} (held : Finset Well)
    (actual lo hi lo' hi' : Well → ℚ)
    (lower : ∀ w, lo w ≤ lo' w) (upper : ∀ w, hi' w ≤ hi w) :
    (held.filter fun w => lo' w ≤ actual w ∧ actual w ≤ hi' w).card ≤
      (held.filter fun w => lo w ≤ actual w ∧ actual w ≤ hi w).card := by
  apply Finset.card_le_card
  intro w hw
  obtain ⟨h, left, right⟩ := Finset.mem_filter.mp hw
  exact Finset.mem_filter.mpr ⟨h, (lower w).trans left, right.trans (upper w)⟩

end GeoLean.Oil.ShaleGasProduction

namespace GeoLean.Oil.ShaleGasProduction

alias arps_harmonic_rate_nonincreasing :=
  GeoLean.Statistics.XiaoLearningChecks.arps_harmonic_rate_nonincreasing

alias fayetteville_production_from_pressure :=
  GeoLean.Statistics.XiaoLearningDerivations.fayetteville_production_from_pressure
alias marcellus_phase_identifiability :=
  GeoLean.Statistics.XiaoLearningDerivations.marcellus_phase_identifiability
alias marcellus_printed_scenarios :=
  GeoLean.Statistics.XiaoLearningDerivations.marcellus_printed_scenarios

end GeoLean.Oil.ShaleGasProduction
