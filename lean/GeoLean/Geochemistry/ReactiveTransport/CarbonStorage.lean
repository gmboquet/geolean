import Mathlib.Tactic

/-! # Carbon inventories, gas sorption, and mineral trapping in reservoirs -/

namespace GeoLean.Geochemistry.ReactiveReservoirBalance

namespace Xiao

/-- Initial bulk volume percentages in the two columns of Table 1,
    Xiao, Xu and Pruess, Energy Procedia 1 (2009), p. 1785.
    The last row in each list is the printed pore fraction in percent. -/
def siliciclasticInitialPct : List ℚ :=
  [40.6, 1.41, 1.35, 0.7, 13.86, 5.74, 4.8, 1.19, 0.35, 30]

def carbonateInitialPct : List ℚ :=
  [1.0, 1.5, 63.0, 0.6, 0.5, 1.2, 0.6, 1.6, 0, 30]

theorem printed_table_volume_closes :
    siliciclasticInitialPct.sum = 100 ∧ carbonateInitialPct.sum = 100 := by
  norm_num [siliciclasticInitialPct, carbonateInitialPct, List.sum_cons]

/-- Charge per formula unit for Table 1's smectite sheet and the supplied
    interlayer cation. The hydroxyl groups contribute two further oxygen and
    two hydrogen atoms in addition to the ten sheet oxygen atoms. -/
def smectiteCharge (interlayerCount interlayerValence : ℚ) : ℚ :=
  interlayerCount * interlayerValence + 2 * 0.26 + 3 * 1.77 + 4 * 3.97 - 2 * 12 + 2

/-- The printed Ca-smectite row specifies Na at occupancy 0.145.
    The charge test uses Na⁺ and Ca²⁺ valences at that same occupancy. -/
theorem printed_calcium_smectite_charge :
    smectiteCharge 0.145 1 = -0.145 ∧ smectiteCharge 0.145 2 = 0 := by
  norm_num [smectiteCharge]

end Xiao

#print axioms Xiao.printed_table_volume_closes
#print axioms Xiao.printed_calcium_smectite_charge

end GeoLean.Geochemistry.ReactiveReservoirBalance

namespace GeoLean.Geochemistry.XiaoTransportChecks

/-- Carbon on a single mass basis in gas, residual, aqueous and mineral
pools. The sum bounds each pool and recovers the balance across the rig. -/
theorem trap_partitions_bound_carbon {initial injected escaped mobile residual dissolved mineral : ℝ}
    (mobileNonnegative : 0 ≤ mobile) (residualNonnegative : 0 ≤ residual)
    (dissolvedNonnegative : 0 ≤ dissolved) (mineralNonnegative : 0 ≤ mineral)
    (balance : initial + injected = escaped + mobile + residual + dissolved + mineral) :
    mobile ≤ initial + injected - escaped ∧ residual ≤ initial + injected - escaped ∧
      dissolved ≤ initial + injected - escaped ∧ mineral ≤ initial + injected - escaped := by
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Binary competitive Langmuir sorption, Liu et al. (2013), Eq. (2).
The products of affinity, partial gas share and pressure are a and b.
The combined normalized occupancy is strictly below one. -/
theorem competitive_langmuir_capacity {a b : ℝ} (aNonnegative : 0 ≤ a) (bNonnegative : 0 ≤ b) :
    let denom := 1 + a + b
    0 ≤ a / denom ∧ 0 ≤ b / denom ∧ a / denom + b / denom < 1 := by
  dsimp only
  have denom : 0 < 1 + a + b := by linarith
  refine ⟨div_nonneg aNonnegative denom.le, div_nonneg bNonnegative denom.le, ?_⟩
  rw [← add_div, div_lt_one denom]
  linarith

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.XiaoReservoirInitialData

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

#print axioms natural_co2_initial_volume_inconsistent
#print axioms natural_co2_rounding_excludes_closure
#print axioms new_albany_loading_threshold
#print axioms new_albany_residual_range

end GeoLean.Geochemistry.XiaoReservoirInitialData

namespace GeoLean.Geochemistry.XiaoTransportChapters

/-- Songliao, §1.3.2.3 and Table 1.8, p. 26. The amounts sum to the printed
total, whereas the percentage row leaves five percentage points unassigned. -/
theorem songliao_printed_partition :
    (0.29 + 0.16 + 0.19 : ℚ) = 0.64 ∧
    (100 - (41.02 + 25.06 + 28.92) : ℚ) = 5 ∧
    (100 * 0.29 / 0.64 : ℚ) = 45.3125 := by norm_num

/-- Even the upper rounding endpoints of all three published shares cannot
account for an exhaustive gas/aqueous/solid inventory. -/
theorem songliao_shares_exclude_closure (gas aqueous solid : ℚ)
    (hg : gas ≤ 41.025) (ha : aqueous ≤ 25.065) (hs : solid ≤ 28.925) :
    gas + aqueous + solid < 100 := by linarith

/-- Chapter 2, Table 2.1, p. 67. Each accessible primary-mineral volume is
in m³ and each reaction fraction is in [0,1]. Carbon that can be fixed in
this anorthite/illite assemblage cannot exceed its tabulated potential in kg. -/
theorem two_mineral_trapping_capacity (anorthite illite reactedA reactedI : ℚ)
    (hA : 0 ≤ anorthite) (hI : 0 ≤ illite)
    (rA : 0 ≤ reactedA ∧ reactedA ≤ 1) (rI : 0 ≤ reactedI ∧ reactedI ≤ 1) :
    let carbon := 436.4 * anorthite * reactedA + 78.42 * illite * reactedI
    0 ≤ carbon ∧ carbon ≤ 436.4 * anorthite + 78.42 * illite := by
  dsimp
  constructor
  · exact add_nonneg (mul_nonneg (by positivity) rA.1) (mul_nonneg (by positivity) rI.1)
  · nlinarith [mul_nonneg hA (sub_nonneg.mpr rA.2), mul_nonneg hI (sub_nonneg.mpr rI.2)]

#print axioms songliao_printed_partition
#print axioms songliao_shares_exclude_closure
#print axioms two_mineral_trapping_capacity

end GeoLean.Geochemistry.XiaoTransportChapters
