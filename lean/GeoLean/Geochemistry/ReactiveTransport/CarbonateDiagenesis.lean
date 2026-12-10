import GeoLean.Geochemistry.ReactiveTransport.MineralPorosity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fin.VecNotation

/-! # Carbonate replacement, compaction, and pore evolution -/

namespace GeoLean.Geochemistry.XiaoTransportChecks

/-- In the reflux replacement model each mole of new dolomite uses one mole
of magnesium. No independent recycled source is included in this ledger. -/
theorem reflux_magnesium_limits_replacement {initial delivered dolomite remaining : ℝ}
    (remainingNonnegative : 0 ≤ remaining)
    (magnesiumBalance : initial + delivered = dolomite + remaining) :
    dolomite ≤ initial + delivered := by linarith

/-- Independent Ketton micro-CT comparison, Menke et al. (2015), Table 1.
A constant rate fitted to the first two porosities misses the third even
when each printed value may differ by half its last displayed place. -/
theorem ketton_excludes_constant_rate {atZero at67 at149 intercept rate : ℚ}
    (first : 0.1715 ≤ atZero ∧ atZero ≤ 0.1725)
    (second : 0.2615 ≤ at67 ∧ at67 ≤ 0.2625)
    (third : 0.3195 ≤ at149 ∧ at149 ≤ 0.3205)
    (fitInitial : atZero = intercept) (fitFirst : at67 = intercept + 67 * rate) :
    at149 + 0.049 < intercept + 149 * rate := by
  linarith [first.1, first.2, second.1, second.2, third.1, third.2]

/-- An independent endpoint retains a discrepancy of more than 4.7
percentage points even with independent rounding allowances on all
three scan times and porosities. -/
theorem ketton_excludes_constant_rate_with_time_rounding
    {t₀ t₁ t₂ atZero at67 at149 intercept rate : ℚ}
    (initialTime : -0.5 ≤ t₀ ∧ t₀ ≤ 0.5)
    (fittingTime : 66.5 ≤ t₁ ∧ t₁ ≤ 67.5)
    (endpointTime : 148.5 ≤ t₂ ∧ t₂ ≤ 149.5)
    (first : 0.1715 ≤ atZero ∧ atZero ≤ 0.1725)
    (second : 0.2615 ≤ at67 ∧ at67 ≤ 0.2625)
    (third : 0.3195 ≤ at149 ∧ at149 ≤ 0.3205)
    (fitInitial : atZero = intercept + t₀ * rate)
    (fitFirst : at67 = intercept + t₁ * rate) :
    at149 + 0.047 < intercept + t₂ * rate := by
  have growth : at67 - atZero = (t₁ - t₀) * rate := by
    rw [fitInitial, fitFirst]
    ring
  have timePositive : 0 < t₁ - t₀ := by linarith [initialTime.2, fittingTime.1]
  have ratePositive : 0 < rate := by
    apply (mul_pos_iff_of_pos_left timePositive).mp
    rw [← growth]
    linarith [second.1, first.2]
  have growthBound : (t₁ - t₀) * rate ≤ 68 * rate :=
    mul_le_mul_of_nonneg_right (by linarith [initialTime.1, fittingTime.2]) ratePositive.le
  have rateBound : (89 / 68000 : ℚ) ≤ rate := by
    linarith [growth, growthBound, second.1, first.2]
  have endpointDuration : (81 : ℚ) ≤ t₂ - t₁ := by
    linarith [endpointTime.1, fittingTime.2]
  have extrapolated := mul_le_mul endpointDuration rateBound (by norm_num)
    (by linarith : 0 ≤ t₂ - t₁)
  rw [sub_mul] at extrapolated
  linarith [second.1, third.2, fitFirst]

theorem ketton_nominal_prediction :
    (0.172 : ℚ) + (0.262 - 0.172) * 149 / 67 = 12467 / 33500 ∧
      (12467 : ℚ) / 33500 - 0.320 = 1747 / 33500 := by
  norm_num

/-- Two calcites and aqueous magnesium produce one dolomite and one
aqueous calcium. Coordinates count Ca, Mg, carbonate units and charge. -/
theorem dolomite_replacement_balances :
    (fun i : Fin 4 => 2 * (![1, 0, 1, 0] : Fin 4 → ℤ) i + (![0, 1, 0, 2] : Fin 4 → ℤ) i) =
      (fun i => (![1, 1, 2, 0] : Fin 4 → ℤ) i + (![1, 0, 0, 2] : Fin 4 → ℤ) i) := by
  funext i
  fin_cases i <;> decide

#print axioms ketton_excludes_constant_rate_with_time_rounding
#print axioms ketton_nominal_prediction

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.XiaoReservoirInitialData

/-- Al-Helal, Whitaker and Xiao (2012), Table 2. Input concentrations of dissolved
magnesium in the Ibis Pond and synthetic feedwaters are 0.137 and 0.0994 mol/L.
Discharged Mg is counted in moles. Each mole of replacement dolomite uses one
mole Mg in the reaction of Whitaker and Xiao (2010), Eq. (1). -/
structure RefluxStep where
  ibisLitres : ℚ
  syntheticLitres : ℚ
  dischargeMg : ℚ
  replacement : ℚ

def deliveredMg (s : RefluxStep) : ℚ :=
  0.137 * s.ibisLitres + 0.0994 * s.syntheticLitres

/-- Component conservation on the entire flow domain during one interval.
The only external inputs in this specialization are the named feedwaters.
Any Mg in an untracked boundary stream must be added before applying it. -/
def finalMg : ℚ → List RefluxStep → ℚ
  | m, [] => m
  | m, s :: ss => finalMg (m + deliveredMg s - s.dischargeMg - s.replacement) ss

theorem integrated_reflux_magnesium (initial : ℚ) (steps : List RefluxStep) :
    finalMg initial steps + (steps.map RefluxStep.replacement).sum +
        (steps.map RefluxStep.dischargeMg).sum =
      initial + (steps.map deliveredMg).sum := by
  induction steps generalizing initial with
  | nil => simp [finalMg]
  | cons s ss ih =>
    simp only [finalMg, List.map_cons, List.sum_cons]
    linarith [ih (initial + deliveredMg s - s.dischargeMg - s.replacement)]

/-- Initially calcite-equilibrated seawater, 0.0551 mol/L Mg (Table 2).
The reduction includes replacement as the only Mg sink besides export.
Additional nonnegative sinks can only tighten the bound. -/
theorem reflux_extent_from_feed (initialLitres : ℚ) (steps : List RefluxStep)
    (finalNonnegative : 0 ≤ finalMg (0.0551 * initialLitres) steps)
    (exportNonnegative : 0 ≤ (steps.map RefluxStep.dischargeMg).sum) :
    (steps.map RefluxStep.replacement).sum ≤
      0.0551 * initialLitres + (steps.map deliveredMg).sum := by
  linarith [integrated_reflux_magnesium (0.0551 * initialLitres) steps]

/-- Fixed-volume parcel in Jones and Xiao (2005), pp. 578–579, Fig. 1.
One mole replacement dissolves two calcites and deposits one dolomite.
Additional dolomite overgrowth and anhydrite occupy pore volume. -/
theorem reflux_cement_threshold
    (bulk solid calciteV dolomiteV anhydriteV replaced overgrowth anhydrite : ℚ)
    (positiveBulk : 0 < bulk) :
    ReactiveReservoirBalance.poreFraction bulk
        (solid - 2 * replaced * calciteV + (replaced + overgrowth) * dolomiteV +
          anhydrite * anhydriteV) < ReactiveReservoirBalance.poreFraction bulk solid ↔
      replaced * (2 * calciteV - dolomiteV) <
        overgrowth * dolomiteV + anhydrite * anhydriteV := by
  unfold ReactiveReservoirBalance.poreFraction
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right positiveBulk]
  constructor <;> intro h <;> linarith only [h]

/-- Compacting-facies porosity in Jones and Xiao (2006), p. 1255, Eq. (1),
and Jones and Xiao, South Atlantic study, p. 1254, Eq. (1). Depth is in km. -/
noncomputable def compactedPorosity (reducible b residual depth : ℝ) : ℝ :=
  reducible * Real.exp (-b * depth) + residual

/-- The Tengiz halite row gives (0.01, 0, 0.01). Applying Eq. (1)
literally at any depth conflicts with the separate 0.01 fixed prescription
in the text below Table 1 (p. 1256). A code can implement that override. -/
theorem tengiz_halite_literal_closure (depth : ℝ) :
    compactedPorosity 0.01 0 0.01 depth = 0.02 ∧
      compactedPorosity 0.01 0 0.01 depth ≠ 0.01 := by
  norm_num [compactedPorosity, Real.exp_zero]

/-- South Atlantic Table 1 and Eq. (1) give the same b and residual porosity
for grainstone and microbial boundstone. Thus their modeled porosity ordering
persists at every finite burial depth. -/
theorem south_atlantic_porosity_order (depth : ℝ) :
    compactedPorosity 0.30 0.50 0.05 depth <
      compactedPorosity 0.35 0.50 0.05 depth := by
  unfold compactedPorosity
  linarith [Real.exp_pos (-(0.50 : ℝ) * depth)]

#print axioms integrated_reflux_magnesium
#print axioms reflux_extent_from_feed
#print axioms reflux_cement_threshold
#print axioms tengiz_halite_literal_closure
#print axioms south_atlantic_porosity_order

end GeoLean.Geochemistry.XiaoReservoirInitialData

namespace GeoLean.Geochemistry.XiaoTransportChapters

/-- Fig. 3.4 and §3.3.3, p. 118, give nominal pore-fraction changes
+0.005 in fractures and -0.004 in the matrix per 10 kyr. Treat the printed
approximations as nominal inputs to a two-support calculation at fixed
positive bulk volume. An areal fraction alone need not be a volume weight. -/
theorem fracture_matrix_net_opening (fractureBulk matrixBulk : ℚ)
    (f : 0 ≤ fractureBulk) (m : 0 < matrixBulk) :
    0 < 0.005 * fractureBulk - 0.004 * matrixBulk ↔
      (4 / 9 : ℚ) < fractureBulk / (fractureBulk + matrixBulk) := by
  rw [lt_div_iff₀ (add_pos_of_nonneg_of_pos f m)]
  constructor <;> intro h <;> linarith

#print axioms fracture_matrix_net_opening

end GeoLean.Geochemistry.XiaoTransportChapters
