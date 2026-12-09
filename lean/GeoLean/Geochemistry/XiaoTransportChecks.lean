import GeoLean.Geochemistry.ReactiveReservoirBalance

/-! Source-scoped consequences of reaction, storage, transport and closure
laws used in the Xiao publication collection. Quantities must share the
units and spatial support specified in their corresponding models. -/

namespace GeoLean.Geochemistry.XiaoTransportChecks

open GeoLean.Geochemistry.ReactiveReservoirBalance (poreFraction)

/-- In the reflux replacement model each mole of new dolomite uses one mole
of magnesium. No independent recycled source is included in this ledger. -/
theorem reflux_magnesium_limits_replacement {initial delivered dolomite remaining : ℝ}
    (remainingNonnegative : 0 ≤ remaining)
    (magnesiumBalance : initial + delivered = dolomite + remaining) :
    dolomite ≤ initial + delivered := by linarith

/-- A fixed-salinity linearized density law drives the stated upward flux
over a warm/cold Darcy contrast with no opposing pressure drive. -/
theorem geothermal_density_drives_flow {warm cold reference density expansion mobility gravity : ℝ}
    (temperatureContrast : cold < warm) (positiveDensity : 0 < density)
    (positiveExpansion : 0 < expansion) (positiveMobility : 0 < mobility)
    (positiveGravity : 0 < gravity) :
    0 < mobility * gravity *
      (density * (1 - expansion * (cold - reference)) -
        density * (1 - expansion * (warm - reference))) := by
  have densityDifference :
      density * (1 - expansion * (cold - reference)) -
        density * (1 - expansion * (warm - reference)) =
        density * expansion * (warm - cold) := by ring
  rw [densityDifference]
  exact mul_pos (mul_pos positiveMobility positiveGravity)
    (mul_pos (mul_pos positiveDensity positiveExpansion) (sub_pos.mpr temperatureContrast))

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

/-- Temperature and salinity contribute with opposing signs to a
linearized density contrast in the subsalt convection model. -/
theorem salinity_can_offset_buoyancy {density expansion contraction warming salinification : ℝ}
    (positiveDensity : 0 < density) :
    0 ≤ density * (contraction * salinification - expansion * warming) ↔
      expansion * warming ≤ contraction * salinification := by
  rw [mul_nonneg_iff_of_pos_left positiveDensity, sub_nonneg]

/-- Equal steady flux through both positive conductances gives the
series conductance. The shared flux uses the total head difference. -/
theorem series_connection_transmissibility {left right upstream middle downstream flux : ℝ}
    (leftPositive : 0 < left) (rightPositive : 0 < right)
    (leftLaw : flux = left * (upstream - middle))
    (rightLaw : flux = right * (middle - downstream)) :
    let effective := left * right / (left + right)
    flux = effective * (upstream - downstream) ∧ effective ≤ left ∧ effective ≤ right := by
  dsimp only
  have denom := add_pos leftPositive rightPositive
  have flow : flux * (left + right) = left * right * (upstream - downstream) := by
    linear_combination right * leftLaw + left * rightLaw
  refine ⟨?_, ?_, ?_⟩
  · rw [div_mul_eq_mul_div]
    exact (eq_div_iff denom.ne').mpr flow
  · apply (div_le_iff₀ denom).mpr
    nlinarith [sq_nonneg left]
  · apply (div_le_iff₀ denom).mpr
    nlinarith [sq_nonneg right]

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

/-- At fixed bulk volume, replacement pore gain compares the combined
volume of two consumed calcites with one produced dolomite. -/
theorem replacement_opens_pores_iff {bulk calciteVolume dolomiteVolume extent solid : ℚ}
    (bulkPositive : 0 < bulk) (extentPositive : 0 < extent) :
    poreFraction bulk solid <
      poreFraction bulk (solid - 2 * calciteVolume * extent + dolomiteVolume * extent) ↔
      dolomiteVolume < 2 * calciteVolume := by
  unfold poreFraction
  rw [sub_lt_sub_iff_left, div_lt_div_iff_of_pos_right bulkPositive]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_right _ extentPositive.le
    linarith
  · intro h
    have scaled := mul_lt_mul_of_pos_right h extentPositive
    linarith

/-- First-power affinity member of Chapter 1's mineral-kinetic law.
Positive means dissolution on this choice of rate sign. -/
theorem undersaturation_drives_dissolution {coefficient saturation : ℝ}
    (coefficientPositive : 0 < coefficient) :
    0 < coefficient * (1 - saturation) ↔ saturation < 1 := by
  rw [mul_pos_iff_of_pos_left coefficientPositive, sub_pos]

/-- With a positive transmissibility, the local capillary entry closure
has zero gas leakage exactly when the imposed pressure drop is below or
at the entry threshold. -/
theorem capillary_entry_blocks_gas {transmissibility pressureDrop entryPressure : ℝ}
    (positive : 0 < transmissibility) :
    transmissibility * max 0 (pressureDrop - entryPressure) = 0 ↔ pressureDrop ≤ entryPressure := by
  rw [mul_eq_zero, or_iff_right positive.ne']
  constructor
  · intro h
    have bounded := le_max_right (0 : ℝ) (pressureDrop - entryPressure)
    linarith
  · intro h
    exact max_eq_left (sub_nonpos.mpr h)

/-- The accreted sediment increment and the original layer contribute
their pore volumes on the same bulk-volume basis. -/
theorem deposition_mixes_pore_volume {oldVolume newVolume oldPorosity newPorosity lower upper : ℝ}
    (oldNonnegative : 0 ≤ oldVolume) (newNonnegative : 0 ≤ newVolume)
    (totalPositive : 0 < oldVolume + newVolume)
    (oldRange : lower ≤ oldPorosity ∧ oldPorosity ≤ upper)
    (newRange : lower ≤ newPorosity ∧ newPorosity ≤ upper) :
    let joined := (oldVolume * oldPorosity + newVolume * newPorosity) / (oldVolume + newVolume)
    lower ≤ joined ∧ joined ≤ upper := by
  dsimp only
  constructor
  · apply (le_div_iff₀ totalPositive).mpr
    nlinarith [mul_le_mul_of_nonneg_left oldRange.1 oldNonnegative,
      mul_le_mul_of_nonneg_left newRange.1 newNonnegative]
  · apply (div_le_iff₀ totalPositive).mpr
    nlinarith [mul_le_mul_of_nonneg_left oldRange.2 oldNonnegative,
      mul_le_mul_of_nonneg_left newRange.2 newNonnegative]

/-- Use the chapter's fixed-support mineral-volume relation to propagate
a solid-volume approximation error to porosity. -/
theorem mineral_volume_error_bounds_porosity {bulk solid computed radius : ℚ}
    (bulkPositive : 0 < bulk) (solidBound : |solid - computed| ≤ radius) :
    |poreFraction bulk computed - poreFraction bulk solid| ≤ radius / bulk := by
  have difference : poreFraction bulk computed - poreFraction bulk solid =
      (solid - computed) / bulk := by
    unfold poreFraction
    rw [sub_div]
    ring
  rw [difference, abs_div, abs_of_pos bulkPositive]
  exact div_le_div_of_nonneg_right solidBound bulkPositive.le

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

/-- In a thermal recovery cell, the transfer from the steam to the rock
is internal. The combined inventory changes by net externally delivered
energy, independently of the common heat-exchange coefficient. -/
theorem steam_exchange_energy_budget (steam rock delivered exhausted lost exchanged : ℝ) :
    (steam + delivered - exhausted - exchanged) + (rock + exchanged - lost) =
      steam + rock + delivered - exhausted - lost := by ring

/-- Local linear adsorption approximation to the groundwater case.
Retardation uses the same dissolved concentration basis on both pools. -/
theorem linear_sorption_retards_transport {velocity porosity density distribution : ℝ}
    (velocityNonnegative : 0 ≤ velocity) (porosityPositive : 0 < porosity)
    (densityNonnegative : 0 ≤ density) (distributionNonnegative : 0 ≤ distribution) :
    let factor := 1 + density * distribution / porosity
    0 ≤ velocity / factor ∧ velocity / factor ≤ velocity := by
  dsimp only
  have added := div_nonneg (mul_nonneg densityNonnegative distributionNonnegative) porosityPositive.le
  have factor : 0 < 1 + density * distribution / porosity := by linarith
  refine ⟨div_nonneg velocityNonnegative factor.le, (div_le_iff₀ factor).mpr ?_⟩
  nlinarith [mul_nonneg velocityNonnegative added]

/-- Closed, equal-volume two-cell diffusion under a bounded explicit
Courant factor. The same interface flux leaves one cell and enters the
other. The result certifies positivity and exact inventory closure. -/
theorem two_cell_diffusion_step {left right courant : ℝ}
    (leftNonnegative : 0 ≤ left) (rightNonnegative : 0 ≤ right)
    (courantNonnegative : 0 ≤ courant) (courantUpper : courant ≤ 1) :
    let nextLeft := (1 - courant) * left + courant * right
    let nextRight := (1 - courant) * right + courant * left
    0 ≤ nextLeft ∧ 0 ≤ nextRight ∧ nextLeft + nextRight = left + right := by
  dsimp only
  have retention := sub_nonneg.mpr courantUpper
  exact ⟨add_nonneg (mul_nonneg retention leftNonnegative) (mul_nonneg courantNonnegative rightNonnegative),
    add_nonneg (mul_nonneg retention rightNonnegative) (mul_nonneg courantNonnegative leftNonnegative),
    by ring⟩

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

/-- For two equal-volume cells, the unresolved covariance gives the
exact gap between averaging local bimolecular rates and using the
product of the spatial means. -/
theorem two_cell_bimolecular_mean_defect (rate a₁ a₂ b₁ b₂ : ℝ) :
    (rate * a₁ * b₁ + rate * a₂ * b₂) / 2 -
        rate * ((a₁ + a₂) / 2) * ((b₁ + b₂) / 2) =
      rate * (a₁ - a₂) * (b₁ - b₂) / 4 := by ring

#print axioms ketton_excludes_constant_rate_with_time_rounding
#print axioms ketton_nominal_prediction

end GeoLean.Geochemistry.XiaoTransportChecks
