import GeoLean.Continuum.OrientedMeshConservation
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

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

open GeoLean.Continuum.OrientedMeshConservation
open GeoLean.Geochemistry.XiaoReservoirInitialData

/-- Integrated balances for a fixed set of cells. A signed interior transfer
appears once on each side of an internal interface. Boundary input, export
and internal consumption are distinct. The signed defect is the discrepancy
of the implemented update, bounded on each cell in extensive units. -/
structure Budget (Cell Edge : Type) [Fintype Cell] [Fintype Edge] [DecidableEq Cell] where
  mesh : Mesh Cell Edge
  flux : Edge → ℚ
  initial : Cell → ℚ
  final : Cell → ℚ
  feed : Cell → ℚ
  discharge : Cell → ℚ
  consumed : Cell → ℚ
  defect : Cell → ℚ
  error : Cell → ℚ
  bound : ∀ c, |defect c| ≤ error c
  update : ∀ c, final c = initial c + feed c - discharge c - consumed c +
    incoming mesh flux c - outgoing mesh flux c + defect c

namespace Budget

variable {Cell Edge : Type} [Fintype Cell] [Fintype Edge] [DecidableEq Cell]
    (b : Budget Cell Edge)

/-- Propagate cellwise errors without cancellation assumptions. -/
theorem enclosure :
    |(∑ c, b.final c) + (∑ c, b.discharge c) + (∑ c, b.consumed c) -
      (∑ c, b.initial c) - (∑ c, b.feed c)| ≤ ∑ c, b.error c := by
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => b.update c)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, total_incoming, total_outgoing] at h
  rw [h]
  convert (Finset.abs_sum_le_sum_abs b.defect Finset.univ).trans
    (Finset.sum_le_sum fun c _ => b.bound c) using 2
  ring

/-- One mole Mg for each mole of replacement dolomite. Additional Mg
sinks are allowed. Any internal source of mobilized Mg must be added to
the available stock before applying this bound. -/
theorem replacement_limit (extent : Cell → ℚ)
    (retained : ∀ c, 0 ≤ b.final c) (exported : ∀ c, 0 ≤ b.discharge c)
    (uptake : ∀ c, extent c ≤ b.consumed c) :
    (∑ c, extent c) ≤ (∑ c, b.initial c) + (∑ c, b.feed c) + (∑ c, b.error c) := by
  have h := (abs_le.mp b.enclosure).2
  have finalNonneg := Finset.sum_nonneg (s := Finset.univ) (fun c _ => retained c)
  have outNonneg := Finset.sum_nonneg (s := Finset.univ) (fun c _ => exported c)
  have m := Finset.sum_le_sum (s := Finset.univ) (fun c _ => uptake c)
  linarith

/-- Jones and Xiao (2005), pp. 580–581. Normalize to 1 L bulk
initially containing 650 cm³ calcite and 350 mL seawater. Read Table 2
concentrations as mmol/L and use 36.93 cm³/mol for calcite. Two
calcites are dissolved per replacement. Even allocating all initial Mg
to replacement, the 186 ppt brine requirement exceeds 25.9 L if the
total absolute balance error is at most 1 mmol. -/
theorem ralph_sink_complete_replacement (extent : Cell → ℚ) (litres : ℚ)
    (retained : ∀ c, 0 ≤ b.final c) (exported : ∀ c, 0 ≤ b.discharge c)
    (uptake : ∀ c, extent c ≤ b.consumed c)
    (initialMg : (∑ c, b.initial c) = 0.35 * 0.0551)
    (onlyRalphSink : (∑ c, b.feed c) = 0.339 * litres)
    (complete : 2 * 36.93 * (∑ c, extent c) = 650)
    (accuracy : (∑ c, b.error c) ≤ 0.001) :
    25.9 < litres := by
  linarith [b.replacement_limit extent retained exported uptake]

/-- A 365-day year and a basal flux in mW/m² give 31536 joules per
m² per year per unit flux. Include all advective and conductive
nonbasal boundary exchanges in the net outward term. -/
theorem basal_energy (flux years area outward : ℚ)
    (base : (∑ c, b.feed c) = flux / 1000 * area * (years * 365 * 86400))
    (other : (∑ c, b.discharge c) = outward)
    (noInternalSink : ∀ c, b.consumed c = 0) :
    |(∑ c, b.final c) - (∑ c, b.initial c) + outward -
      31536 * flux * area * years| ≤ ∑ c, b.error c := by
  have h := b.enclosure
  simp only [base, other, noInternalSink, Finset.sum_const_zero] at h
  convert h using 2
  ring

/-- Tengiz at 2 Myr. Rearranging the integrated heat equation fixes
a test of the excess above the initial thermal state including net
boundary losses. No assumption of a closed top is made. -/
theorem tengiz_heat (area outward : ℚ)
    (base : (∑ c, b.feed c) = 0.044 * area * (2000000 * 365 * 86400))
    (other : (∑ c, b.discharge c) = outward)
    (noInternalSink : ∀ c, b.consumed c = 0) :
    |(∑ c, b.final c) - (∑ c, b.initial c) + outward -
      2775168000000 * area| ≤ ∑ c, b.error c := by
  have h := b.basal_energy 44 2000000 area outward (by norm_num at base ⊢; exact base)
    other noInternalSink
  convert h using 2
  ring

end Budget

/-- Figure 4 in Jones and Xiao (2005). Even a fully replaced 1 L
parcel cannot offset the reported 12 vol% peak anhydrite cement at
one Myr. Allow a half percentage point of display rounding on that
peak. Extra dolomite overgrowth can only increase the loss. -/
theorem anhydrite_peak_pore_loss (replaced overgrowth cement : ℚ)
    (stock : 2 * 36.93 * replaced ≤ 650) (growth : 0 ≤ overgrowth)
    (peak : 115 ≤ 45.94 * cement) :
    ReactiveReservoirBalance.poreFraction 1000
      (650 - 2 * 36.93 * replaced + 64.34 * (replaced + overgrowth) + 45.94 * cement)
      < 0.319 := by
  unfold ReactiveReservoirBalance.poreFraction
  linarith

/-- The two front criteria on p. 584 differ even for pure replacement
with no cement. In one litre of bulk, replacing 6.25 mol produces just
over 400 cm³ dolomite but less than 70% of the remaining solids. -/
theorem reflux_front_masks_differ :
    let dolomite : ℚ := 6.25 * 64.34
    let calcite : ℚ := 650 - 2 * 6.25 * 36.93
    0 < calcite ∧ 0.40 < dolomite / 1000 ∧ dolomite / (dolomite + calcite) < 0.70 := by
  norm_num

/-- Two distinct porosities in the South Atlantic study share the same
fractional compaction law relative to their residual. The ordering of
absolute porosity does not identify different decay rates. -/
theorem south_atlantic_equal_fractional_loss (depth : ℝ) :
    (0.40 - compactedPorosity 0.35 0.50 0.05 depth) / 0.35 =
    (0.35 - compactedPorosity 0.30 0.50 0.05 depth) / 0.30 := by
  unfold compactedPorosity
  ring

end GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

/-- Humid platform at 100 kyr. At fixed bulk volume sum the two pore
volumes before taking a fraction. The 40% fracture porosity can coexist
with a net loss if fractures occupy too little of the rock. -/
theorem humid_platform_threshold (fraction porosity : ℚ)
    (partition : porosity = fraction * 0.40 + (1-fraction) * 0.31) :
    0.35 < porosity ↔ 4/9 < fraction := by
  constructor <;> intro h <;> linarith

/-- A bound on the volume-weighted mean when the two porosities are
rounded to whole percentage points. Require both endmember volumes
nonnegative on the same sample support. -/
theorem humid_platform_rounding (fraction fracture matrix : ℚ)
    (bounds : 0 ≤ fraction ∧ fraction ≤ 1)
    (f : |fracture - 0.40| ≤ 0.005) (m : |matrix - 0.31| ≤ 0.005) :
    |fraction * fracture + (1-fraction) * matrix - (0.31+0.09*fraction)| ≤ 0.005 := by
  rcases abs_le.mp f with ⟨a,b⟩
  rcases abs_le.mp m with ⟨c,d⟩
  have hn : 0 ≤ 1-fraction := by linarith [bounds.2]
  apply abs_le.mpr
  constructor
  · linarith [mul_le_mul_of_nonneg_left a bounds.1, mul_le_mul_of_nonneg_left c hn]
  · linarith [mul_le_mul_of_nonneg_left b bounds.1, mul_le_mul_of_nonneg_left d hn]

/-- Fig. 10 sharp-interface specialization with equal surface pressure
and positive common gravity. Hydrostatic balance on the two columns
constrains head, conditional on a 15 m interface depth below sea level. -/
theorem freshwater_head (p₀ p g salt head : ℚ) (gravity : 0 < g)
    (density : 1025 ≤ salt ∧ salt ≤ 1026)
    (fresh : p = p₀ + 1000*g*(head+15))
    (brine : p = p₀ + salt*g*15) :
    0.375 ≤ head ∧ head ≤ 0.390 := by
  have h : 1000*(head+15) = salt*15 := by
    apply mul_left_cancel₀ gravity.ne'
    linarith
  constructor <;> linarith [density.1, density.2]

end GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

/-! Reflux end members. Volume fractions refer to unit bulk rock unless a
solid fraction is named. Mineral volumes are in hundredths of cm³/mol. -/

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis.RefluxProfiles

/-- Convert a two-for-one calcite replacement balance to the mineral
fractions of the solid reported on the depth profiles. Only anhydrite
may add non-carbonate solid. The initial solid has 1% dolomite. -/
theorem profile_balance {initial final d a replaced : ℝ}
    (calcite : (1 - initial) * 0.99 - (1 - final) * (1 - d - a) = 7386 * replaced)
    (dolomite : (1 - final) * d - (1 - initial) * 0.01 = 6434 * replaced) :
    (1 - final) * (6434 * (1 - a) + 952 * d) = (1 - initial) * (6434 + 952 * 0.01) := by
  linarith only [calcite, dolomite]

/-- The profile inversion is unique when some carbonate remains. -/
theorem profile_inversion {initial final d a : ℝ}
    (carbon : (1 - final) * (6434 * (1 - a) + 952 * d) =
      (1 - initial) * (6434 + 952 * 0.01))
    (positive : 0 < 6434 * (1 - a) + 952 * d) :
    final = 1 - (1 - initial) * (6434 + 952 * 0.01) / (6434 * (1 - a) + 952 * d) := by
  have h := (eq_div_iff positive.ne').mpr carbon
  linarith only [h]

theorem profile_pore_loss {initial final d a : ℝ}
    (carbon : (1 - final) * (6434 * (1 - a) + 952 * d) =
      (1 - initial) * (6434 + 952 * 0.01))
    (solid : 0 < 1 - initial)
    (positive : 0 < 6434 * (1 - a) + 952 * d) :
    final < initial ↔ 952 * (d - 0.01) < 6434 * a := by
  have eq : (initial - final) * (6434 * (1 - a) + 952 * d) =
      (1 - initial) * (6434 * a - 952 * (d - 0.01)) := by linarith only [carbon]
  rw [← sub_pos, ← mul_pos_iff_of_pos_right positive, eq, mul_pos_iff_of_pos_left solid, sub_pos]

/-- The literal rational exponent 2.26 = 113/50 cannot give a real
fiftieth root of the 113th power of 1 − Ω in supersaturation. -/
theorem supersaturated_power_impossible {omega : ℝ} (supersaturated : 1 < omega) :
    ¬ ∃ r : ℝ, r ^ 50 = (1 - omega) ^ 113 := by
  rintro ⟨r, h⟩
  have hn : (1 - omega) ^ 113 < 0 :=
    (show Odd 113 by decide).pow_neg (sub_neg.mpr supersaturated)
  have hp : 0 ≤ r ^ 50 := (show Even 50 by decide).pow_nonneg r
  linarith only [hp, h, hn]

/-- Time in kyr and advance in m per 100 kyr. A single constant-speed
interpretation of the reported front misses even a relaxed 130 m ceiling. -/
theorem constant_advance_overshoot {onset speed start depth : ℝ}
    (t : onset ≤ 335.5) (v : 21.5 ≤ speed) (z : 0 ≤ start)
    (at_one_myr : depth = start + (1000 - onset) * speed / 100) :
    142.8 < depth := by
  have h := mul_le_mul (show (664.5 : ℝ) ≤ 1000 - onset by linarith) v
    (by norm_num) (by linarith : 0 ≤ 1000 - onset)
  linarith only [h, z, at_one_myr]

/-- One square metre of a section with the stated inventory floors.
The hypotheses allow background magnesium in up to 400 m³ of seawater. -/
theorem section_minimum_feed {initial volume replacement remainder : ℝ}
    (before : initial ≤ 55.1 * 400) (amount : 2700000 ≤ replacement)
    (nonneg : 0 ≤ remainder)
    (balance : initial + 137 * volume = replacement + remainder) :
    19547 < volume := by
  have bound := XiaoTransportChecks.reflux_magnesium_limits_replacement nonneg balance
  linarith only [before, amount, bound]

/-- A constant-volume precursor with ≥35% pores cannot supply the
entire altered Arab C dolomite volume by calcite replacement. -/
theorem arab_c_additional_dolomite {initial altered additional : ℝ}
    (fresh : 35 ≤ initial) (plug : 74.75 ≤ altered)
    (capacity : 7386 * (altered - additional) ≤ 6434 * (100 - initial)) :
    18.12 < additional := by
  linarith only [fresh, plug, capacity]

end GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis.RefluxProfiles

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

/-- Tengiz Fig. 18B. For continuous layers the common tangential
gradient gives the arithmetic mean conductivity. Equal normal flux
makes resistances additive. Mud permeability is 10⁻⁵ D and horizontal
grain permeability is 1 D. This bound holds at every thickness fraction. -/
theorem tengiz_layer_bound {f a kx kz : ℚ}
    (mud : 0 ≤ f ∧ f ≤ 1) (grain : 1 ≤ a ∧ a ≤ 1000)
    (parallel : kx = 1 - f + f / 100000)
    (series : 1 / kz = (1 - f) * a + 100000 * f) :
    kx / kz ≤ 26000 := by
  have h : 0 ≤ 1 - f := sub_nonneg.mpr mud.2
  have width := mul_le_mul_of_nonneg_left grain.2 h
  have k : 0 ≤ kx := by linarith [mud.1]
  rw [div_eq_mul_one_div, series]
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_right width _) k)
  rw [parallel]
  nlinarith only [sq_nonneg (2*f - 1), mud.1, mul_nonneg mud.1 h]

/-- In the stated ten-percent continuous bed geometry the ratio ranges
from 9000 to 9811, inclusive of both limiting grain anisotropies. -/
theorem tengiz_tenth_bed {a ratio : ℚ} (grain : 1 ≤ a ∧ a ≤ 1000)
    (law : ratio = (0.9 + 0.1 / 100000) * (0.9 * a + 10000)) :
    9000 < ratio ∧ ratio < 9811 := by
  constructor <;> linarith [grain.1, grain.2]

end GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

/-- Early burial. With 1% seed dolomite, two-for-one replacement and
nonnegative anhydrite, a gain of 13 absolute porosity points is impossible.
This does not exclude a *relative* gain of 13 percent. -/
theorem burial_pore_ceiling {h p d a : ℝ}
    (initial : 0 ≤ h ∧ h < 1) (final : p ≤ 1)
    (solid : d + a ≤ 1) (cement : 0 ≤ a)
    (carbon : (1 - p) * (6434 * (1 - a) + 952 * d) =
      (1 - h) * (6434 + 952 * 0.01)) :
    p - h ≤ 0.99 * (1 - h) * (1 - 6434 / 7386) ∧ p - h < 0.13 := by
  have maxvol : 6434 * (1 - a) + 952 * d ≤ 7386 := by linarith
  have limit := mul_le_mul_of_nonneg_left maxvol (sub_nonneg.mpr final)
  constructor <;> linarith only [carbon, limit, initial.1]

/-- One m³ of initial rock with 41.73% pores, 99% of the solid calcite.
Two calcite moles (73.86 cm³) consume one Mg. Even if all initial pore
water contributes, the seawater volume must exceed 144 m³. -/
theorem burial_minimum_feed {mol water exported : ℚ}
    (exchange : 73.86 * mol = 1000000 * (1 - 0.4173) * 0.99)
    (balance : 54 * (0.4173 + water) = mol + exported) (rest : 0 ≤ exported) :
    7800 < mol ∧ 144 < water := by
  constructor <;> linarith

/-- Fixed water volume with initial Mg, Ca and sulfate of 54, 9 and 28
mmol/L. Count anhydrite precipitation separately from calcite exchange. -/
theorem burial_water_closure {mg ca sulfate replacement cement : ℚ}
    (magnesium : mg = 54 - replacement) (calcium : ca = 9 + replacement - cement)
    (sulfur : sulfate = 28 - cement) :
    (ca - 9) + (28 - sulfate) = 54 - mg := by
  linarith

end GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

/-- Eq. 2, South Atlantic. For each Table 1 carbonate facies the
directional log permeability in mD is at most the grainstone horizontal
value. Use fractional porosity. -/
theorem atlantic_log_bound {p a b logK : ℚ} (pores : 0 ≤ p)
    (facies : (a = 10 ∧ b = -5) ∨ (a = 12.3 ∧ b = -3.5) ∨
      (a = 9.5 ∧ b = -3.8) ∨ (a = 9 ∧ b = -5.5))
    (horizontal : logK ≤ a * p + b + 3) :
    logK ≤ 12.3 * p - 0.5 := by
  rcases facies with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

/-- Transfer to a deep A7 marker even allowing a further decade increase.
The uncertainties in the digitized inputs are hypotheses. -/
theorem atlantic_a7_gap {p model observed : ℚ}
    (phi : p ≤ 0.07534) (reading : 2.45333 ≤ observed)
    (envelope : model ≤ 12.3 * p - 0.5 + 1) :
    1.0266 < observed - model := by
  linarith

/-- Constant density 1000 kg/m³, outward water volume per year and
a linear equilibrium response of −10⁻⁶ mol/kg/K. Steady water
conservation cancels both reference temperature and concentration.
Positive net uptake is precipitation in mol/yr. -/
theorem atlantic_thermal_uptake {F : Type*} (faces : Finset F) (q t : F → ℚ)
    (c ref : ℚ) (steady : ∑ i ∈ faces, q i = 0) :
    -1000 * (∑ i ∈ faces, q i * (c - 0.000001 * t i)) =
      0.001 * ∑ i ∈ faces, q i * (t i - ref) := by
  have h (u : F → ℚ) (v w : ℚ) :
      ∑ i ∈ faces, q i * (v + w * u i) = w * ∑ i ∈ faces, q i * u i := by
    calc
      _ = ∑ i ∈ faces, (q i * v + w * (q i * u i)) :=
        Finset.sum_congr rfl (fun _ _ => by ring)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, steady,
        zero_mul, zero_add, Finset.mul_sum]
  have l := h t c (-0.000001)
  have r := h t (-ref) 1
  simp only [one_mul, neg_mul, ← sub_eq_add_neg, neg_add_eq_sub] at l r
  rw [l, r]
  ring

end GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis

alias reflux_magnesium_limits_replacement :=
  GeoLean.Geochemistry.XiaoTransportChecks.reflux_magnesium_limits_replacement
alias ketton_excludes_constant_rate :=
  GeoLean.Geochemistry.XiaoTransportChecks.ketton_excludes_constant_rate
alias ketton_excludes_constant_rate_with_time_rounding :=
  GeoLean.Geochemistry.XiaoTransportChecks.ketton_excludes_constant_rate_with_time_rounding
alias ketton_nominal_prediction :=
  GeoLean.Geochemistry.XiaoTransportChecks.ketton_nominal_prediction
alias dolomite_replacement_balances :=
  GeoLean.Geochemistry.XiaoTransportChecks.dolomite_replacement_balances

export GeoLean.Geochemistry.XiaoReservoirInitialData
  (RefluxStep deliveredMg finalMg compactedPorosity)
alias integrated_reflux_magnesium :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.integrated_reflux_magnesium
alias reflux_extent_from_feed :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.reflux_extent_from_feed
alias reflux_cement_threshold :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.reflux_cement_threshold
alias tengiz_halite_literal_closure :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.tengiz_halite_literal_closure
alias south_atlantic_porosity_order :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.south_atlantic_porosity_order

alias fracture_matrix_net_opening :=
  GeoLean.Geochemistry.XiaoTransportChapters.fracture_matrix_net_opening

end GeoLean.Geochemistry.ReactiveTransport.CarbonateDiagenesis
