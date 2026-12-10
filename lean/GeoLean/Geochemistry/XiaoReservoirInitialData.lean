import GeoLean.Geochemistry.XiaoTransportChecks

/-!
# Source-specific initial data, boundary inputs and constitutive laws

All quantities below share a fixed bulk support for the duration of the stated
model. The reaction extents and the boundary water volumes are independent
inputs. The results constrain admissible histories without selecting a history.
-/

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

/-- Xiao et al. (2011), Energy Procedia 4, p. 4692, Table 2. Express all
entries as percentages of one bulk support. No renormalization. -/
def naturalCO2Solids : List ℚ :=
  [40.6, 1.41, 1.35, 0.7, 13.86, 5.74, 4.8, 3.19, 0.35]

theorem natural_co2_initial_volume_inconsistent :
    naturalCO2Solids.sum = 72 ∧ naturalCO2Solids.sum + 30 = 102 ∧
      ¬ ∃ pore : ℚ, pore = 30 ∧ pore + naturalCO2Solids.sum = 100 := by
  norm_num [naturalCO2Solids, List.sum_cons]

/-- Each of the nine solid entries has at least one decimal place and the
pore entry is integral. Even allowing each solid a 0.05 percentage-point
downward shift and porosity a half-point downward shift, closure fails. -/
theorem natural_co2_rounding_excludes_closure (actualSolid actualPore : ℚ)
    (solidLower : naturalCO2Solids.sum - 9 * 0.05 ≤ actualSolid)
    (poreLower : 30 - 0.5 ≤ actualPore) :
    100 < actualSolid + actualPore := by
  have h := natural_co2_initial_volume_inconsistent.1
  linarith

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

/-- Liu et al. (2013), New Albany, Eq. (2), p. 115 and Table 1, p. 117.
Binary CO₂/CH₄ gas, p in psi, mole fraction y of CO₂. Loadings use the
table's common standard-volume per rock-mass basis. -/
def newAlbanyDenominator (p y : ℚ) : ℚ :=
  1 + p * (0.000896 * y + 0.001119 * (1 - y))

def newAlbanyCO2Loading (p y : ℚ) : ℚ :=
  510.1 * 0.000896 * y * p / newAlbanyDenominator p y

def newAlbanyCH4Loading (p y : ℚ) : ℚ :=
  119.5 * 0.001119 * (1-y) * p / newAlbanyDenominator p y

/-- The critical gas composition for equal sorbed amounts follows from the
two measured capacities and affinities. Pressure cancels only at p > 0. -/
theorem new_albany_loading_threshold (p y : ℚ) (hp : 0 < p)
    (hy : 0 ≤ y) (hcy : y ≤ 1) :
    newAlbanyCH4Loading p y < newAlbanyCO2Loading p y ↔
      1337205 / 5907701 < y := by
  have hcy' : 0 ≤ 1 - y := sub_nonneg.mpr hcy
  have hD : 0 < newAlbanyDenominator p y := by
    unfold newAlbanyDenominator
    positivity
  unfold newAlbanyCH4Loading newAlbanyCO2Loading
  rw [div_lt_div_iff_of_pos_right hD, ← sub_pos]
  have hfactor :
      510.1 * 0.000896 * y * p - 119.5 * 0.001119 * (1-y) * p =
      p * (0.5907701 * y - 0.1337205) := by ring
  rw [hfactor, mul_pos_iff_of_pos_left hp]
  constructor <;> intro h <;> linarith

/-- Eq. (3), p. 115. Land's drainage-to-imbibition rule returns a trapped
saturation in the physical interval between the critical and peak saturation.
There is no universal positive lower bound on the *increase* over critical. -/
theorem new_albany_residual_range (critical peak land : ℚ)
    (hs : critical ≤ peak) (hc : 0 ≤ land) :
    let trapped := critical + (peak-critical) / (1 + land * (peak-critical))
    critical ≤ trapped ∧ trapped ≤ peak := by
  dsimp
  have hdelta : 0 ≤ peak - critical := sub_nonneg.mpr hs
  have hden : 0 < 1 + land * (peak - critical) := by positivity
  constructor
  · linarith [div_nonneg hdelta hden.le]
  · have h : (peak - critical) / (1 + land * (peak - critical)) ≤ peak - critical := by
      apply (div_le_iff₀ hden).2
      nlinarith [mul_nonneg hc (sq_nonneg (peak - critical))]
    linarith

/-- Tartakovsky, ch. 11, Eqs. (11.13)–(11.18), Figs. 11.2–11.4. A slab of
the inlet is fed on two disjoint supports. Fraction f of the inlet carries A
and 1-f carries B. A coarse uniformly mixed cell initialized by those same
mean concentrations can produce product before either pure stream can.
Rate is the local, instantaneous normalized bimolecular rate. -/
theorem segregated_inlet_rate_defect (a b k f : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (hf : 0 < f) (hF : f < 1) :
    let coarse := k * (f*a) * ((1-f)*b)
    let localMean := f * (k*a*0) + (1-f) * (k*0*b)
    coarse - localMean = k * a * b * f * (1-f) ∧ 0 < coarse - localMean := by
  dsimp
  constructor
  · ring
  · simp only [mul_zero, zero_mul, add_zero, sub_zero]
    exact mul_pos (mul_pos hk (mul_pos hf ha)) (mul_pos (sub_pos.mpr hF) hb)

#print axioms integrated_reflux_magnesium
#print axioms reflux_extent_from_feed
#print axioms reflux_cement_threshold
#print axioms natural_co2_initial_volume_inconsistent
#print axioms natural_co2_rounding_excludes_closure
#print axioms tengiz_halite_literal_closure
#print axioms south_atlantic_porosity_order
#print axioms new_albany_loading_threshold
#print axioms new_albany_residual_range
#print axioms segregated_inlet_rate_defect

end GeoLean.Geochemistry.XiaoReservoirInitialData
