import GeoLean.Geochemistry.ReactiveTransport.ComponentBalance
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

/-! ## From local species balances to reported injected-carbon inventories -/

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

open GeoLean.Continuum.OrientedMeshConservation
open GeoLean.Geochemistry.ReactiveReservoirBalance

/-- On a finite oriented mesh take one reporting interval as the unit
of time. Fluxes, reaction extents and boundary transfers are integrated
over that interval. Before injection there is no injected-carbon label.
The cumulative input includes every source of that label. Production
and any other outward transfer are counted in the export. -/
structure InjectionRun (Cell Edge Species Reaction : Type)
    [Fintype Cell] [Fintype Edge] [Fintype Species] [Fintype Reaction] [DecidableEq Cell] where
  mesh : Mesh Cell Edge
  weight : Species → ℚ
  stoich : Reaction → Species → ℚ
  extent : Cell → Reaction → ℚ
  flux : Species → Edge → ℚ
  stock : Cell → Species → ℚ
  source : Cell → Species → ℚ
  sink : Cell → Species → ℚ
  conserved : ∀ j, ∑ i, weight i * stoich j i = 0
  balance : ∀ cell i, stock cell i = afterStep mesh (flux i) (fun _ => 0)
    (fun c => ∑ j, stoich j i * extent c j) (fun c => source c i) (fun c => sink c i) 1 cell

namespace InjectionRun

variable {Cell Edge Species Reaction : Type} [Fintype Cell] [Fintype Edge]
  [Fintype Species] [Fintype Reaction] [DecidableEq Cell]
  (run : InjectionRun Cell Edge Species Reaction)

def total (inventory : Cell → Species → ℚ) : ℚ :=
  ∑ i, run.weight i * (∑ c, inventory c i)

/-- Internal face flux and transfer between carriers cancel exactly.
The conclusion uses the standard volume of the injected carbon label. -/
theorem closes : run.total run.source = run.total run.stock + run.total run.sink := by
  have h := global_component_balance run.mesh run.weight run.stoich run.extent run.flux
    (fun _ _ => 0) run.stock run.source run.sink 1 run.conserved run.balance
  simp only [Finset.sum_const_zero, mul_zero, zero_add, one_mul] at h
  unfold total
  linarith

end InjectionRun

/-!
Liu et al. (2013), pp. 117–118. Stocks and cumulative flows below use the
same standard-volume basis, in MMscf. Each printed two-decimal number is
allowed an independent half-last-place error. These checks use the printed
endpoints and explicitly state the stock and flow assumptions.
-/
namespace NewAlbany

open GeoLean.Geochemistry.XiaoReservoirInitialData

/-- Under a common 30-year production definition, the Case 1 totals in
sections 4.1 and 4.2 have disjoint rounding intervals. -/
theorem incompatible_case_one (production : ℚ)
    (first : |production - 266.05| ≤ 0.005)
    (second : |production - 263.96| ≤ 0.005) : False := by
  linarith [(abs_le.mp first).1, (abs_le.mp second).2]

/-- Once total injected CO₂ is the only source of the label, disjoint
terminal adsorbed, free and residual inventories plus nonnegative export
cannot account for the reported Case 3 totals. -/
theorem incompatible_case_three (injected adsorbed free residual exported : ℚ)
    (input : |injected - 180.80| ≤ 0.005)
    (sorption : |adsorbed - 172.80| ≤ 0.005)
    (mobile : |free - 7.64| ≤ 0.005)
    (trapped : |residual - 0.40| ≤ 0.005)
    (export_nonneg : 0 ≤ exported)
    (budget : injected = adsorbed + free + residual + exported) : False := by
  linarith [(abs_le.mp input).2, (abs_le.mp sorption).1,
    (abs_le.mp mobile).1, (abs_le.mp trapped).1]

/-- The Case 4 one-layer calculation was scaled by ten in the report.
An additional sink or export of at least 0.975 MMscf is needed to close
the printed partition at that scale. -/
theorem case_four_unallocated (injected adsorbed residual dissolved free : ℚ)
    (input : |injected - 184.82| ≤ 0.005)
    (sorption : |adsorbed - 173.12| ≤ 0.005)
    (trapped : |residual - 0.65| ≤ 0.005)
    (solute : |dissolved - 2.00| ≤ 0.005)
    (mobile : |free - 8.05| ≤ 0.005) :
    0.975 ≤ injected - (adsorbed + residual + dissolved + free) ∧
    injected - (adsorbed + residual + dissolved + free) ≤ 1.025 := by
  rcases abs_le.mp input with ⟨_, _⟩
  rcases abs_le.mp sorption with ⟨_, _⟩
  rcases abs_le.mp trapped with ⟨_, _⟩
  rcases abs_le.mp solute with ⟨_, _⟩
  rcases abs_le.mp mobile with ⟨_, _⟩
  constructor <;> linarith

/-- Direct transfer of the Table 1 pure-gas law to the pressure in
Nuttall (2013), KGS RI 17, abstract, on a common scf/ton basis. -/
theorem blan_nominal_gap : 77 < newAlbanyCO2Loading 812 1 - 137.7 := by
  norm_num [newAlbanyCO2Loading, newAlbanyDenominator]

/-- At the lower printed limits of all three positive inputs the
loading is still above 214.65. The comparison uses the upper reported
isotherm estimate, including only display precision. -/
theorem blan_transfer_gap (capacity affinity pressure estimate : ℚ)
    (cap : 510.05 ≤ capacity) (aff : 0.0008955 ≤ affinity)
    (press : 811.5 ≤ pressure) (reading : estimate ≤ 137.75) :
    76.9 < capacity * (affinity * pressure) / (1 + affinity * pressure) - estimate := by
  have product_bound : (0.0008955 : ℚ) * 811.5 ≤ affinity * pressure :=
    mul_le_mul aff press (by norm_num) (by linarith)
  have positive : 0 < affinity * pressure := by linarith
  have capacity_bound := mul_le_mul_of_nonneg_right cap positive.le
  have bound : 214.65 < capacity * (affinity * pressure) / (1 + affinity * pressure) := by
    apply (lt_div_iff₀ (by linarith : 0 < 1 + affinity * pressure)).mpr
    linarith
  linarith

variable {Cell Edge Species Reaction : Type} [Fintype Cell] [Fintype Edge]
  [Fintype Species] [Fintype Reaction] [DecidableEq Cell]
  (run : InjectionRun Cell Edge Species Reaction)

/-- Even allowing additional unreported stocks, the Case 3 figures
cannot be outputs of a conservative mesh with nonnegative net export. -/
theorem case_three_from_cells (adsorbed free residual : ℚ)
    (input : |run.total run.source - 180.80| ≤ 0.005)
    (sorption : |adsorbed - 172.80| ≤ 0.005)
    (mobile : |free - 7.64| ≤ 0.005)
    (trapped : |residual - 0.40| ≤ 0.005)
    (disjoint : adsorbed + free + residual ≤ run.total run.stock)
    (outward : 0 ≤ run.total run.sink) : False := by
  apply incompatible_case_three _ _ _ _ (run.total run.sink +
    (run.total run.stock - (adsorbed + free + residual))) input sorption mobile trapped
  · exact add_nonneg outward (sub_nonneg.mpr disjoint)
  · linarith [run.closes]

/-- With no unreported stocks, the scaled Case 4 partition requires
this interval for export through all production and domain boundaries.
Consequently a no-export model cannot yield these observations. -/
theorem case_four_from_cells (adsorbed residual dissolved free : ℚ)
    (input : |run.total run.source - 184.82| ≤ 0.005)
    (sorption : |adsorbed - 173.12| ≤ 0.005)
    (trapped : |residual - 0.65| ≤ 0.005)
    (solute : |dissolved - 2.00| ≤ 0.005)
    (mobile : |free - 8.05| ≤ 0.005)
    (exhaustive : run.total run.stock = adsorbed + residual + dissolved + free) :
    0.975 ≤ run.total run.sink ∧ run.total run.sink ≤ 1.025 := by
  have bounds := case_four_unallocated _ _ _ _ _ input sorption trapped solute mobile
  rw [run.closes, exhaustive, add_sub_cancel_left] at bounds
  exact bounds

end NewAlbany

end GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

section ChapterBudgets

variable {Cell Edge Species Reaction : Type} [Fintype Cell] [Fintype Edge]
  [Fintype Species] [Fintype Reaction] [DecidableEq Cell]
  (run : InjectionRun Cell Edge Species Reaction)

/-- Chapter 1, pp. 11–14 and Table 1.8. Use integrated cell balances
in Mt CO₂-equivalent, with 365 days per year. For the final listed total
to be exhaustive, nearly all injected label must have left the domain.
The share printed for the gas phase is inconsistent independently of
that export, even allowing half a last digit in all three numbers. -/
theorem songliao_export_and_share (gas share : ℚ)
    (schedule : run.total run.source = 20 * 86400 * 365 * 100 / 10^9)
    (stock : |run.total run.stock - 0.64| ≤ 0.005)
    (mobile : |gas - 0.29| ≤ 0.005) (pct : |share - 41.02| ≤ 0.005) :
    (62.427 ≤ run.total run.sink ∧ run.total run.sink ≤ 62.437) ∧
      share * run.total run.stock < 100 * gas := by
  rcases abs_le.mp stock with ⟨lo, hi⟩
  have m := mul_le_mul_of_nonneg_right
    (show share ≤ 41.025 by linarith [(abs_le.mp pct).2])
    (show 0 ≤ run.total run.stock by linarith)
  exact ⟨⟨by linarith [run.closes], by linarith [run.closes]⟩,
    by linarith [(abs_le.mp mobile).1]⟩

/-- Chapter 2, Sleipner schedule on p. 72. At the time of the reported
mineral share, net export and non-mineral stores together must exceed
24.25 Mt on an injected-label basis. With no lateral export the bound
applies to the retained non-mineral stores alone. -/
theorem sleipner_nonmineral_budget (mineral : ℚ)
    (schedule : run.total run.source = 25)
    (limited : mineral < 0.03 * run.total run.source) :
    24.25 < run.total run.stock - mineral + run.total run.sink ∧
    (run.total run.sink = 0 → 24.25 < run.total run.stock - mineral) := by
  constructor
  · linarith [run.closes]
  · intro closed
    linarith [run.closes]

end ChapterBudgets

#print axioms songliao_export_and_share
#print axioms sleipner_nonmineral_budget

end GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

open GeoLean.Continuum.OrientedMeshConservation

namespace NewAlbany

/-- Case 1, 30 yr of depletion, pp. 117–118. Free gas moves through
the fracture/matrix mesh, adsorbed methane is immobile. Desorption is
an integrated signed exchange. In particular the result also holds
when some cells readsorb methane. The only boundary flux is production.
Inventories and cumulative flows are on a common standard volume basis. -/
theorem depletion_from_cells {Cell Edge : Type}
    [Fintype Cell] [Fintype Edge] [DecidableEq Cell]
    (mesh : Mesh Cell Edge) (flux : Edge → ℚ)
    (gas₀ gas₁ sorbed₀ sorbed₁ desorb produced : Cell → ℚ)
    (gas : ∀ c, gas₁ c = afterStep mesh flux gas₀ desorb (fun _ => 0) produced 1 c)
    (surface : ∀ c, sorbed₁ c = sorbed₀ c - desorb c)
    (ogip : |((∑ c, gas₀ c) + (∑ c, sorbed₀ c)) - 2667.04| ≤ 0.005)
    (adsorbed : |(∑ c, sorbed₀ c) - 1901.06| ≤ 0.005)
    (production : |(∑ c, produced c) - 266.05| ≤ 0.005)
    (exchange : |(∑ c, desorb c) - 164.16| ≤ 0.005) :
    |(∑ c, gas₁ c) - 664.09| ≤ 0.020 ∧
    |(∑ c, sorbed₁ c) - 1736.90| ≤ 0.010 ∧
    |((∑ c, gas₁ c) + (∑ c, sorbed₁ c)) - 2400.99| ≤ 0.010 := by
  have mobile := global_inventory_from_local_balance mesh flux gas₀ gas₁ desorb
    (fun _ => 0) produced 1 gas
  simp only [Finset.sum_const_zero, add_zero, one_mul] at mobile
  have bound := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => surface c)
  rw [Finset.sum_sub_distrib] at bound
  rcases abs_le.mp ogip with ⟨_, _⟩
  rcases abs_le.mp adsorbed with ⟨_, _⟩
  rcases abs_le.mp production with ⟨_, _⟩
  rcases abs_le.mp exchange with ⟨_, _⟩
  simp only [abs_le]
  constructor
  · constructor <;> linarith
  · constructor <;> constructor <;> linarith

/-- Test the exact rate-cap interpretation with a five-year window at
most 1830 days long (even allowing five leap days). The unit is MMscf
for the modeled fracture stage. The printed rate may instead be rounded. -/
theorem rate_cap_conflict (days : ℕ) (volume : Fin days → ℚ)
    (window : days ≤ 1830) (cap : ∀ d, volume d ≤ 0.1)
    (caseTwo : |(∑ d, volume d) - 183.82| ≤ 0.005) : False := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun d _ => cap d)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hd : (days : ℚ) ≤ 1830 := by exact_mod_cast window
  linarith [(abs_le.mp caseTwo).1]

end NewAlbany

/-- McElmo tracer control, Gilfillan et al. (2009), Table 1. Each well
retains a fraction of the same source CO₂/³He ratio. Conservative He
and positive remaining CO₂ at YB-2 allow a relative loss estimate that
eliminates the unknown source ratio. Ratios are in units of 10⁹.
Use the two reported one-sigma ranges as deterministic intervals. -/
theorem mcelmo_relative_loss (source high low : ℚ)
    (positive : 0 < source)
    (yb : |source * high - 8.74| ≤ 0.20)
    (he : |source * low - 0.68| ≤ 0.15) :
    0.9028 < 1 - low / high ∧ 1 - low / high < 0.9408 := by
  rcases abs_le.mp yb with ⟨y₁, y₂⟩
  rcases abs_le.mp he with ⟨h₁, h₂⟩
  have highPos : 0 < high := (mul_pos_iff_of_pos_left positive).mp (by linarith)
  constructor
  · rw [lt_sub_comm, div_lt_iff₀ highPos]
    apply (mul_lt_mul_iff_right₀ positive).mp
    linarith
  · rw [sub_lt_comm, lt_div_iff₀ highPos]
    apply (mul_lt_mul_iff_right₀ positive).mp
    linarith

/-- Assume the same annulus, same time and same porosity observable on
two meshes. Each error allowance bounds one computed result against
the common target. The result does not assume an order of convergence. -/
theorem refinement_error_floor (a b truth ea eb : ℚ)
    (low : |a - truth| ≤ ea) (high : |b - truth| ≤ eb) :
    |a - b| ≤ ea + eb := by
  rcases abs_le.mp low with ⟨_, _⟩
  rcases abs_le.mp high with ⟨_, _⟩
  apply abs_le.mpr
  constructor <;> linarith

/-- Carbonate with H₂S at 100 years in the independently reconstructed
four-grid study. The range reported for the same annulus exceeds 0.31512.
At least one mesh error exceeds 0.15756 porosity fraction, regardless
of the unknown common reference value. -/
theorem acid_gas_carbonate_floor (a b truth : ℚ)
    (spread : 0.31512 < b - a) :
    0.15756 < |a - truth| ∨ 0.15756 < |b - truth| := by
  by_contra! h
  have d := refinement_error_floor b a truth _ _ h.2 h.1
  linarith [(abs_le.mp d).2]

end GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonStorage.NewAlbany

/-- Pure methane at pressure p is an upper bound on the loading with
competitive carbon dioxide at the same total pressure. a and b are
the dimensionless CH₄ and CO₂ partial activities, respectively. -/
theorem pure_methane_bound {capacity a b full : ℚ}
    (capacity0 : 0 ≤ capacity) (ha : 0 ≤ a) (hb : 0 ≤ b) (mix : a ≤ full) :
    capacity * a / (1 + a + b) ≤ capacity * full / (1 + full) := by
  apply (div_le_div_iff₀ (by linarith : 0 < 1 + a + b) (by linarith : 0 < 1 + full)).mpr
  have h := mul_le_mul_of_nonneg_left mix capacity0
  have f : 0 ≤ full := ha.trans mix
  linarith [mul_nonneg (mul_nonneg capacity0 f) hb]

/-- Broadened upper inputs in psia and scf/short ton for Table 1.
The reference depth may be anywhere in a 101 ft interval and the
pressure may include a 15 psi surface offset. -/
theorem initial_loading {capacity B p a b : ℚ}
    (cap : 0 ≤ capacity ∧ capacity ≤ 119.55)
    (affinity : 0 ≤ B ∧ B ≤ 0.0011195)
    (pressure : 0 ≤ p ∧ p ≤ 533)
    (methane : 0 ≤ a ∧ a ≤ B*p) (other : 0 ≤ b) :
    capacity * a / (1 + a + b) < 44.677 := by
  refine lt_of_le_of_lt (pure_methane_bound cap.1 methane.1 other methane.2) ?_
  have pos := mul_nonneg affinity.1 pressure.1
  have bound := mul_le_mul affinity.2 pressure.2 pressure.1 (by norm_num)
  have top := mul_le_mul_of_nonneg_right cap.2 pos
  apply (div_lt_iff₀ (by linarith : 0 < 1 + B*p)).mpr
  linarith

/-- Upper rock mass in short tons from the domain volume. A bulk density
bound is conservative for grain density with nonnegative void volume. -/
theorem initial_rock_mass {acres thickness density tons : ℚ}
    (area : 0 ≤ acres ∧ acres ≤ 63) (depth : 0 ≤ thickness ∧ thickness ≤ 101)
    (rho : 0 ≤ density ∧ density ≤ 2450)
    (geometry : tons * 907.18474 ≤ acres * thickness * density * 43560 * 0.3048^3) :
    tons < 21196543 := by
  have s := mul_le_mul area.2 depth.2 depth.1 (by norm_num)
  have m := mul_le_mul s rho.2 rho.1 (by norm_num)
  linarith

/-- Both fracture and matrix rock mass must be charged to the same
volume. No volume may be counted twice. The gap is in MMscf. -/
theorem initial_deficit {Cell : Type} [Fintype Cell]
    (mass load : Cell → ℚ) (printed : ℚ)
    (amount : ∀ i, 0 ≤ mass i) (total : (∑ i, mass i) ≤ 21196543)
    (limits : ∀ i, load i ≤ 44.677)
    (reported : |printed - 1901.06| ≤ 0.005) :
    954 < printed - (∑ i, mass i * load i) / 1000000 := by
  have h := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (limits i) (amount i))
  rw [← Finset.sum_mul] at h
  linarith [(abs_le.mp reported).1]

/-- The Fig. 9c marker, even scaled ten times from one layer, leaves
an unaccounted standard-volume transfer or terminal store. -/
theorem case_four_after_breakthrough {Cell Edge Species Reaction : Type}
    [Fintype Cell] [Fintype Edge] [Fintype Species] [Fintype Reaction] [DecidableEq Cell]
    (run : InjectionRun Cell Edge Species Reaction)
    (adsorbed residual dissolved free produced : ℚ)
    (input : |run.total run.source - 184.82| ≤ 0.005)
    (sorption : |adsorbed - 173.12| ≤ 0.005)
    (trapped : |residual - 0.65| ≤ 0.005)
    (solute : |dissolved - 2.00| ≤ 0.005)
    (mobile : |free - 8.05| ≤ 0.005)
    (exported : produced ≤ 0.056371) :
    0.9186 < (run.total run.stock - (adsorbed + residual + dissolved + free)) +
      (run.total run.sink - produced) := by
  have h := case_four_unallocated _ _ _ _ _ input sorption trapped solute mobile
  linarith [run.closes, h.1]

/-- KGS 2005 Appendix B, core 119139-2A, at 365 psia. The
unmodified paper CH₄ law overpredicts despite last-digit rounding. -/
theorem blocher_transfer {capacity B p uptake : ℚ}
    (cap : 119.45 ≤ capacity) (affinity : 0.0011185 ≤ B)
    (pressure : 364.5 ≤ p) (observed : uptake ≤ 13.45) :
    21.14 < capacity * (B*p) / (1 + B*p) - uptake := by
  have h := mul_le_mul affinity pressure (by norm_num) (by linarith)
  have pos : 0 < B*p := by linarith
  have q := mul_le_mul_of_nonneg_right cap pos.le
  have gt : 34.59 < capacity * (B*p) / (1 + B*p) := by
    apply (lt_div_iff₀ (by linarith : 0 < 1 + B*p)).mpr
    linarith
  linarith

end GeoLean.Geochemistry.ReactiveTransport.CarbonStorage.NewAlbany

/-! Annular readouts, sulfur balance and independent mixed-gas controls. -/
namespace GeoLean.Geochemistry.ReactiveTransport.CarbonStorage.AcidGas

/-- In equal-area annular bins the mean is bounded by the two readout sums. -/
theorem equal_area_enclosure {n : ℕ} (positive : 0 < n)
    (low actual high : Fin n → ℝ)
    (bounds : ∀ i, low i ≤ actual i ∧ actual i ≤ high i) :
    (∑ i, low i) / (n:ℝ) ≤ (∑ i, actual i) / (n:ℝ) ∧
    (∑ i, actual i) / (n:ℝ) ≤ (∑ i, high i) / (n:ℝ) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast positive
  exact ⟨div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (bounds i).1) hn.le,
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => (bounds i).2) hn.le⟩

/-- If a reconstruction and an admissible figure target both approximate the
same annular value, their two absolute errors must cover the separation. -/
theorem carbonate_sulfur_error {model plot value : ℝ}
    (grid : 0.9365910 ≤ model) (trace : plot ≤ 0.2252833) :
    0.7113077 ≤ |model - value| + |value - plot| := by
  linarith [le_abs_self (model - value), le_abs_self (value - plot)]

/-- At 100 yr, 0.2–1 m. The initial noncalcite volume is 0.07.
With all those solids fixed, anhydrite closes the final volume. -/
theorem sulfur_stock {phi calcite sulfate : ℝ}
    (porosity : phi ≤ 0.2252833) (remains : calcite ≤ 0.0036874)
    (volume : phi + calcite + 0.07 + 0.04594 * sulfate = 1) :
    15.2596 < sulfate := by linarith

/-- Sulfur and electron balances for SO₂ converted into sulfate and H₂S,
with oxygen as the only external electron acceptor. -/
theorem sulfur_electron_balance {input sulfate sulfide oxygen : ℝ}
    (sulfur : input = sulfate + sulfide)
    (electrons : 2 * sulfate = 6 * sulfide + 4 * oxygen) :
    oxygen = 2 * sulfate - 1.5 * input ∧
    (oxygen = 0 → input = 4/3 * sulfate ∧ sulfide = sulfate / 3) ∧
    (sulfide = 0 → oxygen = sulfate / 2) := by
  refine ⟨by linarith, ?_, ?_⟩
  · intro h
    constructor <;> linarith
  · intro h
    linarith

/-- If the conditional integrated stock is supplied only by disproportionation,
5 wt% of 100 Mt of dry feed limits the uniform completed thickness. -/
theorem thickness_limit {stock height input : ℝ}
    (need : 103974.7 ≤ stock) (nonneg : 0 ≤ height)
    (source : 4 * stock * height ≤ 3 * input) (budget : input * 64.066 ≤ 5000000000) :
    height < 563 := by
  linarith [mul_le_mul_of_nonneg_right need nonneg]

/-- Mineral stock and total carbon alone allow all splits of the balance
between leakage and unmeasured non-mineral storage. -/
theorem leakage_range {total mineral escaped : ℝ} :
    (∃ stored : ℝ, 0 ≤ stored ∧ 0 ≤ escaped ∧ total = mineral + stored + escaped) ↔
    0 ≤ escaped ∧ escaped ≤ total - mineral := by
  constructor
  · rintro ⟨stored, hs, he, h⟩
    exact ⟨he, by linarith⟩
  · rintro ⟨he, hi⟩
    exact ⟨total - mineral - escaped, by linarith, he, by ring⟩

/-- An inert, unfractionated plume with at least 18.95 mol% H₂S in
the source mixture and less than one ppm of H₂S in the sampled gas. -/
theorem intact_gas_limit {plume fraction background : ℝ}
    (hp : 0 ≤ plume) (hf : 0.1895 ≤ fraction) (hb : 0 ≤ background)
    (nd : plume * fraction + background < 1) : plume < 5.278 := by
  linarith [mul_le_mul_of_nonneg_left hf hp]

/-- Common denominator and common standard molar volume force an identity
for the two Table 5.5 component columns. -/
theorem component_ratio_identity {carbon sulfur xC xS vC vS k d : ℝ}
    (a : vC = carbon * k) (b : vS = sulfur * k)
    (c : xC = carbon * d) (e : xS = sulfur * d) :
    xC * vS - xS * vC = 0 := by
  rw [a, b, c, e]
  ring

/-- Jacob, Appendices C and D. At the least enriched paired sample, the
aqueous molar S/C ratio exceeds 1.387 times the nominal 2:98 inlet even
after the readout and twenty percent sensitivity margins. -/
theorem aqueous_enrichment {s c : ℝ}
    (slo : 0.8 * (0.06 - 0.005) ≤ s) (chi : c ≤ 1.2 * (1.29 + 0.005)) :
    1.387 * c < 49 * s := by linarith

end GeoLean.Geochemistry.ReactiveTransport.CarbonStorage.AcidGas

/-! # Natural CO₂ buffering and the 1,000-year transfer contrast

Xiao et al. (2011), Eqs. 1–5, R1–R3, Table 2 and Figs. 3 and 7.
Image-coordinate bounds are hypotheses, separate from the balance law.
-/

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonStorage.NaturalCarbon

open GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

/-- An activity form of Eq. 2 with pure calcite. Changing the calcium or
water activity also changes the fugacity response to halving hydrogen activity. -/
theorem half_hydrogen {a b K h f g w v : ℝ} (Kpos : 0 < K)
    (before : K * a * w * f = h ^ 2) (later : K * b * v * g = (h / 2) ^ 2) :
    4 * b * v * g = a * w * f := by
  apply mul_left_cancel₀ Kpos.ne'
  linear_combination 4 * later - before

/-- If R1 uses Table 2's Fe-bearing chlorite instead of the magnesium
endmember and all five dolomites are ideal CaMg(CO₃)₂, no Fe carrier
is printed among the products. A closed nonzero extent is impossible. -/
theorem iron_residual {extent : ℝ} (conserved : 2.5 * extent = 0) :
    extent = 0 := by linarith

/-- With fixed activities, let a and b denote the log fugacities
that make R1 and R2 separately equilibrate. The combined reaction
can have zero affinity despite nonzero, opposite individual affinities. -/
theorem combined_is_not_joint {a b f : ℝ} (different : b < a)
    (combined : 5 * (f - a) + 3 * (f - b) = 0) :
    b < f ∧ f < a ∧ ¬ (5 * (f - a) = 0 ∧ 3 * (f - b) = 0) := by
  refine ⟨by linarith, by linarith, ?_⟩
  rintro ⟨ha,hb⟩
  linarith

/-- Figure 3 at 100 °C. The lower raster coordinate denotes higher pressure.
Even a four-pixel movement of each marker leaves their log-pressure
difference at least 34/49 decades. -/
theorem log_gap_at_100 {y₁ y₂ : ℚ} (r₁ : |y₁ - 257| ≤ 4) (r₂ : |y₂ - 299| ≤ 4) :
    34 / 49 ≤ (351 - y₁) / 49 - (351 - y₂) / 49 := by
  linarith [(abs_le.mp r₁).2, (abs_le.mp r₂).1]

/-- Percent injection retained as gas after 1,000 years, from Fig. 7.
At the displayed scale, a four-pixel offset of either calibrated marker
cannot bring the zero-background point within half a point of 17%. -/
theorem figure7 {zero two : ℚ} (z : |zero - 479| ≤ 4) (t : |two - 343| ≤ 4) :
    120 * (544 - zero) / 515 < 16.5 ∧
    29.8 < 120 * (544 - two) / 515 - 120 * (544 - zero) / 515 := by
  constructor <;> linarith [(abs_le.mp z).1, (abs_le.mp t).2]

/-- Each finite run obeys local species balances for a zero-initial
injected label, in Mt CO₂. The complements include exported label.
A gas partition shift alone cannot identify the retained non-gas shift
unless the boundary terms are controlled. -/
theorem non_gas_plus_export {Cell Edge Species Reaction : Type}
    [Fintype Cell] [Fintype Edge] [Fintype Species] [Fintype Reaction] [DecidableEq Cell]
    (base raised : InjectionRun Cell Edge Species Reaction)
    {zero two gas₀ gas₂ : ℚ}
    (z : |zero - 479| ≤ 4) (t : |two - 343| ≤ 4)
    (q₀ : base.total base.source = 0.6 * 10)
    (q₂ : raised.total raised.source = 0.6 * 10)
    (partition₀ : gas₀ = 6 * (120 * (544 - zero) / 515) / 100)
    (partition₂ : gas₂ = 6 * (120 * (544 - two) / 515) / 100) :
    1.788 < (base.total base.stock - gas₀ + base.total base.sink) -
      (raised.total raised.stock - gas₂ + raised.total raised.sink) ∧
    (base.total base.sink = raised.total raised.sink →
      1.788 < (base.total base.stock - gas₀) - (raised.total raised.stock - gas₂)) := by
  have gap := (figure7 z t).2
  have closure₀ := base.closes
  have closure₂ := raised.closes
  constructor
  · linarith
  · intro equal_export
    linarith

end GeoLean.Geochemistry.ReactiveTransport.CarbonStorage.NaturalCarbon

namespace GeoLean.Geochemistry.ReactiveTransport.CarbonStorage

export GeoLean.Geochemistry.ReactiveReservoirBalance.Xiao
  (siliciclasticInitialPct carbonateInitialPct smectiteCharge)
alias printed_table_volume_closes :=
  GeoLean.Geochemistry.ReactiveReservoirBalance.Xiao.printed_table_volume_closes
alias printed_calcium_smectite_charge :=
  GeoLean.Geochemistry.ReactiveReservoirBalance.Xiao.printed_calcium_smectite_charge

alias trap_partitions_bound_carbon :=
  GeoLean.Geochemistry.XiaoTransportChecks.trap_partitions_bound_carbon
alias competitive_langmuir_capacity :=
  GeoLean.Geochemistry.XiaoTransportChecks.competitive_langmuir_capacity

export GeoLean.Geochemistry.XiaoReservoirInitialData
  (naturalCO2Solids newAlbanyDenominator newAlbanyCO2Loading newAlbanyCH4Loading)
alias natural_co2_initial_volume_inconsistent :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.natural_co2_initial_volume_inconsistent
alias natural_co2_rounding_excludes_closure :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.natural_co2_rounding_excludes_closure
alias new_albany_loading_threshold :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.new_albany_loading_threshold
alias new_albany_residual_range :=
  GeoLean.Geochemistry.XiaoReservoirInitialData.new_albany_residual_range

alias songliao_printed_partition :=
  GeoLean.Geochemistry.XiaoTransportChapters.songliao_printed_partition
alias songliao_shares_exclude_closure :=
  GeoLean.Geochemistry.XiaoTransportChapters.songliao_shares_exclude_closure
alias two_mineral_trapping_capacity :=
  GeoLean.Geochemistry.XiaoTransportChapters.two_mineral_trapping_capacity

end GeoLean.Geochemistry.ReactiveTransport.CarbonStorage
