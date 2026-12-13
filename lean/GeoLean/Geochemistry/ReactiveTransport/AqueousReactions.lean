import Mathlib.Tactic

/-! # Aqueous activities, mineral saturation, and nutrient budgets -/

namespace GeoLean.Geochemistry.XiaoTransportChecks

/-- The mass-action form of Xiao et al. (2011), Eq. 2, with unit pure
phase and water activities. Halving hydrogen activity quarters fugacity
at the same calcium activity and equilibrium constant. -/
theorem carbonate_buffer_fugacity_order {calcium equilibrium hydrogen initial after : ℝ}
    (calciumPositive : 0 < calcium) (equilibriumPositive : 0 < equilibrium)
    (first : calcium * equilibrium * initial = hydrogen^2)
    (second : calcium * equilibrium * after = (hydrogen / 2)^2) :
    4 * after = initial := by
  apply mul_left_cancel₀ (mul_pos calciumPositive equilibriumPositive).ne'
  linear_combination 4 * second - first

/-- First-power affinity member of Chapter 1's mineral-kinetic law.
Positive means dissolution on this choice of rate sign. -/
theorem undersaturation_drives_dissolution {coefficient saturation : ℝ}
    (coefficientPositive : 0 < coefficient) :
    0 < coefficient * (1 - saturation) ↔ saturation < 1 := by
  rw [mul_pos_iff_of_pos_left coefficientPositive, sub_pos]

section IonicStrength

variable {Ion : Type*} [Fintype Ion]

noncomputable def ionicStrength (molality charge : Ion → ℝ) : ℝ :=
  (∑ i, molality i * charge i ^ 2) / 2

/-- Chapter 5's molality-based ionic-strength formula is nonnegative
and homogeneous under common dilution or concentration. -/
theorem ionic_strength_scaling (molality charge : Ion → ℝ) (factor : ℝ)
    (nonnegative : ∀ i, 0 ≤ molality i) :
    0 ≤ ionicStrength molality charge ∧
      ionicStrength (fun i => factor * molality i) charge = factor * ionicStrength molality charge := by
  unfold ionicStrength
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (nonnegative i) (sq_nonneg _)) (by norm_num)
  · rw [← mul_div_assoc, Finset.mul_sum]
    simp only [mul_assoc]

end IonicStrength

/-- Nitrogen-flux budget for the three tracked reservoirs in a wetland
cell. Nitrification and denitrification use the same elemental basis. -/
theorem wetland_nitrogen_budget (ammonia nitrate emitted inlet outlet nitrified denitrified : ℝ) :
    (ammonia + inlet - nitrified) + (nitrate + nitrified - denitrified - outlet) +
        (emitted + denitrified) =
      ammonia + nitrate + emitted + inlet - outlet := by ring

/-- The single-substrate Monod member of the chapter's uptake models
has a strict maximum and reaches half that rate at the half-saturation. -/
theorem monod_uptake_bounds {maximum half substrate : ℝ}
    (positiveMaximum : 0 < maximum) (positiveHalf : 0 < half) (nonnegative : 0 ≤ substrate) :
    0 ≤ maximum * substrate / (half + substrate) ∧
      maximum * substrate / (half + substrate) < maximum ∧
      maximum * half / (half + half) = maximum / 2 := by
  have total := add_pos_of_pos_of_nonneg positiveHalf nonnegative
  refine ⟨div_nonneg (mul_nonneg positiveMaximum.le nonnegative) total.le,
    (div_lt_iff₀ total).mpr ?_, ?_⟩
  · nlinarith [mul_pos positiveMaximum positiveHalf]
  · have halfTotal := add_pos positiveHalf positiveHalf
    apply (div_eq_div_iff halfTotal.ne' (by norm_num)).mpr
    ring

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.XiaoTransportChapters

/-- Chapter 5 §5.3.7, Eq. (5.6), pp. 248–249. Bulk inventory, not
concentration, is the conserved extensive quantity. Net boundary flux is
positive into the control volume. An unchanged concentration yields the
printed rate equality at fixed water inventory. -/
theorem sulfate_stationary_rate (water concentration duration netMineral netIn reduced : ℚ)
    (dt : 0 < duration)
    (balance : water * concentration = water * concentration +
      duration * (netMineral + netIn - reduced)) :
    reduced = netMineral + netIn := by
  have h : duration * (netMineral + netIn - reduced) = 0 := by linarith
  have hz := (mul_eq_zero.mp h).resolve_left (ne_of_gt dt)
  linarith

/-- Table 9.18, p. 473, lists medians, in mg N/L, for two specified sand
gradings. Signed errors here are simulation minus measured effluent. -/
theorem wetland_effluent_median_errors :
    ((0.01 - 0.15 : ℚ) = -0.14 ∧ (41.1 - 38.5 : ℚ) = 2.6) ∧
    ((0.16 - 1.20 : ℚ) = -1.04 ∧ (63.0 - 50.0 : ℚ) = 13) := by norm_num

#print axioms sulfate_stationary_rate
#print axioms wetland_effluent_median_errors

end GeoLean.Geochemistry.XiaoTransportChapters

namespace GeoLean.Geochemistry.ReactiveTransport.AqueousReactions

/-- Chapter 5, §5.3.7. Integrated variable-water sulfate inventory.
All amounts are moles per common support. Even constant molality can
coexist with unequal net mineral supply and reduction whenever the
solvent inventory changes. Positive boundary transfer is inward. -/
theorem sulfate_integrated_budget (water conc mineral boundary reduced : ℕ → ℝ)
    (n : ℕ) (balance : ∀ t < n,
      water (t+1) * conc (t+1) = water t * conc t + mineral t + boundary t - reduced t) :
    (∑ t ∈ Finset.range n, reduced t) =
      (∑ t ∈ Finset.range n, (mineral t + boundary t)) +
        water 0 * conc 0 - water n * conc n := by
  let f := fun i => water i * conc i
  have h : (∑ t ∈ Finset.range n, (mineral t + boundary t - reduced t)) = f n - f 0 := by
    rw [← Finset.sum_range_sub f n]
    apply Finset.sum_congr rfl
    intro t ht
    dsimp [f]
    rw [balance t (Finset.mem_range.mp ht)]
    ring
  rw [Finset.sum_sub_distrib] at h
  dsimp [f] at h
  linarith

/-- Chapter 9. Water and nitrogen budgets over an arbitrary sequence
of wetland doses. Inlet and outlet concentrations are flow-weighted
over each interval. Emitted nitrogen is retained in the accounting.
Additional nitrogen species, assimilation and sorption are excluded. -/
theorem wetland_dose_budget
    (water nh no gas added drained inNH outNH inNO outNO nit den : ℕ → ℝ) (n : ℕ)
    (hydraulic : ∀ i < n, water (i+1) = water i + added i - drained i)
    (ammonium : ∀ i < n, water (i+1)*nh (i+1) =
      water i * nh i + added i * inNH i - drained i * outNH i - nit i)
    (nitrate : ∀ i < n, water (i+1)*no (i+1) =
      water i * no i + added i * inNO i + nit i - den i - drained i * outNO i)
    (emitted : ∀ i < n, gas (i+1) = gas i + den i) :
    water n - water 0 = ∑ i ∈ Finset.range n, (added i - drained i) ∧
    (water n * (nh n + no n) + gas n) - (water 0 * (nh 0 + no 0) + gas 0) =
      ∑ i ∈ Finset.range n, (added i * (inNH i + inNO i) - drained i * (outNH i + outNO i)) := by
  constructor
  · rw [← Finset.sum_range_sub water n]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hydraulic i (Finset.mem_range.mp hi)]
    ring
  · let stock := fun i => water i * (nh i + no i) + gas i
    change stock n - stock 0 = _
    rw [← Finset.sum_range_sub stock n]
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    dsimp [stock]
    rw [mul_add, ammonium i h, nitrate i h, emitted i h]
    ring

/-- Chapter 9, Table 9.21, sand simulation 2. If these three components
exhaust COD on the same basis, half-digit rounding cannot close the reported
total. The shortfall is at least 0.34 mg/L. -/
theorem wetland_sand_cod_shortfall (r s i total : ℚ)
    (hr : |r - 0.14| ≤ 0.005) (hs : |s - 0.01| ≤ 0.005)
    (hi : |i - 29.4| ≤ 0.05) (ht : |total - 30.0| ≤ 0.05) :
    0.34 ≤ total - (r+s+i) := by
  linarith [(abs_le.mp hr).2, (abs_le.mp hs).2, (abs_le.mp hi).2, (abs_le.mp ht).1]

#print axioms sulfate_integrated_budget
#print axioms wetland_dose_budget
#print axioms wetland_sand_cod_shortfall

end GeoLean.Geochemistry.ReactiveTransport.AqueousReactions

namespace GeoLean.Geochemistry.ReactiveTransport.AqueousReactions

/-- Hydrotalcite in §5, equation 5.16. Residuals are products less
reactants. The fixed products are six magnesium ions, one bicarbonate
and two aluminate ions. Carbon, magnesium and aluminium already balance. -/
def hydrateResidual (protons waters : ℤ) : ℤ × ℤ × ℤ :=
  (2 * waters + 1 - (16 + 2 * 4 + protons),
   waters + 3 + 2 * 2 - (3 + 16 + 4),
   6 * 2 - 1 - 2 - protons)

theorem printed_hydrate_imbalance :
    hydrateResidual 13 12 = (-12, -4, -4) := by decide

theorem hydrate_balance_iff (a b : ℤ) :
    hydrateResidual a b = (0, 0, 0) ↔ a = 9 ∧ b = 16 := by
  simp only [hydrateResidual, Prod.mk.injEq]
  omega

/-- Any uncompensated positive extent violates conservation in a
sealed component balance, independently of the rate law. -/
theorem hydrate_closed_extent (extent : ℝ)
    (initial final : ℝ)
    (hydrogen : final = initial - 12 * extent)
    (closed : final = initial) : extent = 0 := by linarith

/-- Under the two measured saturation indices the equilibrium
classification changes even with independent perturbations of 0.03. -/
theorem anhydrite_signs (p i : ℚ)
    (pitzer : |p - (-0.662)| ≤ 0.03)
    (association : |i - 0.037| ≤ 0.03) :
    p < 0 ∧ 0 < i := by
  constructor
  · linarith [(abs_le.mp pitzer).2]
  · linarith [(abs_le.mp association).1]

end GeoLean.Geochemistry.ReactiveTransport.AqueousReactions

namespace GeoLean.Geochemistry.ReactiveTransport.AqueousReactions

export GeoLean.Geochemistry.XiaoTransportChecks
  (ionicStrength)
alias carbonate_buffer_fugacity_order :=
  GeoLean.Geochemistry.XiaoTransportChecks.carbonate_buffer_fugacity_order
alias undersaturation_drives_dissolution :=
  GeoLean.Geochemistry.XiaoTransportChecks.undersaturation_drives_dissolution
alias ionic_strength_scaling :=
  GeoLean.Geochemistry.XiaoTransportChecks.ionic_strength_scaling
alias wetland_nitrogen_budget :=
  GeoLean.Geochemistry.XiaoTransportChecks.wetland_nitrogen_budget
alias monod_uptake_bounds :=
  GeoLean.Geochemistry.XiaoTransportChecks.monod_uptake_bounds

alias sulfate_stationary_rate :=
  GeoLean.Geochemistry.XiaoTransportChapters.sulfate_stationary_rate
alias wetland_effluent_median_errors :=
  GeoLean.Geochemistry.XiaoTransportChapters.wetland_effluent_median_errors

end GeoLean.Geochemistry.ReactiveTransport.AqueousReactions
