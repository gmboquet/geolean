import GeoLean.Hydrology.TwoLayerWaterBalance
import GeoLean.Statistics.EfficiencyOptimization
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Soil inventories in Clark et al. (2008), FUSE

DOI 10.1029/2007WR006735, pp. 4–5, Eqs. (1a)–(2c).
State stocks are in mm and the rates and fluxes are in mm/day. The
equations are local in time. The closures that compute the fluxes are
inputs to the ledger, and the resulting runoff is taken before routing.
-/

namespace GeoLean.Hydrology.Clark2008FUSE

open GeoLean.Hydrology.TwoLayerWaterBalance

theorem upper_single (f : Fluxes) :
    (f.precipitation - f.surfaceRunoff) - f.upperEvaporation -
      f.percolation - f.interflow - f.upperOverflow = f.upperRate := rfl

theorem upper_tension_and_free (f : Fluxes) (tensionOverflow : ℝ) :
    ((f.precipitation - f.surfaceRunoff) - f.upperEvaporation - tensionOverflow) +
      (tensionOverflow - f.percolation - f.interflow - f.upperOverflow) = f.upperRate := by
  unfold Fluxes.upperRate
  ring

theorem upper_two_tension_stores (f : Fluxes)
    (primaryEvaporation secondaryEvaporation primaryOverflow tensionOverflow : ℝ)
    (he : f.upperEvaporation = primaryEvaporation + secondaryEvaporation) :
    ((f.precipitation - f.surfaceRunoff) - primaryEvaporation - primaryOverflow) +
      (primaryOverflow - secondaryEvaporation - tensionOverflow) +
      (tensionOverflow - f.percolation - f.interflow - f.upperOverflow) = f.upperRate := by
  unfold Fluxes.upperRate
  rw [he]
  ring

theorem lower_single_baseflow (f : Fluxes)
    (he : f.lowerEvaporation = 0) (ho : f.lowerOverflow = 0) :
    f.percolation - f.baseflow = f.lowerRate := by
  simp [Fluxes.lowerRate, he, ho]

theorem lower_single_with_evaporation (f : Fluxes) :
    f.percolation - f.lowerEvaporation - f.baseflow - f.lowerOverflow = f.lowerRate := rfl

theorem lower_tension_and_parallel_reservoirs (f : Fluxes)
    (tensionFraction tensionOverflow baseflowA baseflowB overflowA overflowB : ℝ)
    (hb : f.baseflow = baseflowA + baseflowB) (ho : f.lowerOverflow = overflowA + overflowB) :
    (tensionFraction * f.percolation - f.lowerEvaporation - tensionOverflow) +
      ((1 - tensionFraction) * f.percolation / 2 + tensionOverflow / 2 - baseflowA - overflowA) +
      ((1 - tensionFraction) * f.percolation / 2 + tensionOverflow / 2 - baseflowB - overflowB) =
      f.lowerRate := by
  unfold Fluxes.lowerRate
  rw [hb, ho]
  ring

/-- Any supported pair of upper and lower state equations yields the
same column budget after its internal transfers have been combined. -/
theorem fuse_column_budget (f : Fluxes) (upper lower : ℝ)
    (hu : upper = f.upperRate) (hl : lower = f.lowerRate) :
    upper + lower + (f.evaporation + f.unroutedRunoff) = f.precipitation := by
  rw [hu, hl]
  exact f.storageRate_balance

noncomputable def tensionFraction (water capacity : ℝ) : ℝ := min water capacity / capacity

theorem tensionFraction_range (water capacity : ℝ) (hw : 0 ≤ water) (hc : 0 < capacity) :
    0 ≤ tensionFraction water capacity ∧ tensionFraction water capacity ≤ 1 := by
  exact ⟨div_nonneg (le_min hw hc.le) hc.le, (div_le_one hc).2 (min_le_right _ _)⟩

/-- In Eqs. (3a) and (3b), the second layer receives the evaporative
demand that remains after the upper layer has supplied its evaporation. -/
theorem sequential_evaporation (demand upperWater upperCapacity lowerWater lowerCapacity : ℝ)
    (hd : 0 ≤ demand) (hu : 0 ≤ upperWater) (huc : 0 < upperCapacity)
    (hl : 0 ≤ lowerWater) (hlc : 0 < lowerCapacity) :
    let e₁ := demand * tensionFraction upperWater upperCapacity
    let e₂ := (demand - e₁) * tensionFraction lowerWater lowerCapacity
    0 ≤ e₁ ∧ 0 ≤ e₂ ∧ e₁ + e₂ ≤ demand := by
  obtain ⟨hu₀, hu₁⟩ := tensionFraction_range upperWater upperCapacity hu huc
  obtain ⟨hl₀, hl₁⟩ := tensionFraction_range lowerWater lowerCapacity hl hlc
  have hleft : 0 ≤ demand - demand * tensionFraction upperWater upperCapacity :=
    sub_nonneg.2 (mul_le_of_le_one_right hd hu₁)
  exact ⟨mul_nonneg hd hu₀, mul_nonneg hleft hl₀, by
    linarith [mul_le_of_le_one_right hleft hl₁]⟩

/-- Eqs. (3c) and (3d) allocate potential evaporation by root fractions.
The two nonnegative fractions exhaust the root distribution. -/
theorem root_weighted_evaporation
    (demand root₁ root₂ upperWater upperCapacity lowerWater lowerCapacity : ℝ)
    (hd : 0 ≤ demand) (hr₁ : 0 ≤ root₁) (hr₂ : 0 ≤ root₂) (hr : root₁ + root₂ = 1)
    (hu : 0 ≤ upperWater) (huc : 0 < upperCapacity)
    (hl : 0 ≤ lowerWater) (hlc : 0 < lowerCapacity) :
    let e₁ := demand * root₁ * tensionFraction upperWater upperCapacity
    let e₂ := demand * root₂ * tensionFraction lowerWater lowerCapacity
    0 ≤ e₁ ∧ 0 ≤ e₂ ∧ e₁ + e₂ ≤ demand := by
  obtain ⟨hu₀, hu₁⟩ := tensionFraction_range upperWater upperCapacity hu huc
  obtain ⟨hl₀, hl₁⟩ := tensionFraction_range lowerWater lowerCapacity hl hlc
  dsimp only
  refine ⟨mul_nonneg (mul_nonneg hd hr₁) hu₀, mul_nonneg (mul_nonneg hd hr₂) hl₀, ?_⟩
  calc
    _ ≤ demand * root₁ + demand * root₂ := add_le_add
      (mul_le_of_le_one_right (mul_nonneg hd hr₁) hu₁)
      (mul_le_of_le_one_right (mul_nonneg hd hr₂) hl₁)
    _ = demand := by rw [← mul_add, hr, mul_one]

/-- A saturated upper store exhausts the sequential demand. With positive
demand, root fraction, and lower storage, the root-weighted lower
evaporation is strictly larger. -/
theorem root_weighted_lower_strict_at_upper_capacity
    (demand root₂ upperWater upperCapacity lowerWater lowerCapacity : ℝ)
    (hd : 0 < demand) (hr₂ : 0 < root₂) (hu : upperCapacity ≤ upperWater)
    (huc : 0 < upperCapacity) (hl : 0 < lowerWater) (hlc : 0 < lowerCapacity) :
    (demand - demand * tensionFraction upperWater upperCapacity) *
      tensionFraction lowerWater lowerCapacity <
      demand * root₂ * tensionFraction lowerWater lowerCapacity := by
  have hup : tensionFraction upperWater upperCapacity = 1 := by
    rw [tensionFraction, min_eq_right hu, div_self huc.ne']
  rw [hup, mul_one, sub_self, zero_mul, tensionFraction]
  exact mul_pos (mul_pos hd hr₂) (div_pos (lt_min hl hlc) hlc)

/-- Eqs. (4c) and (4d) as printed on p. 6. The lower store is its
water content in Table 1, and the other flux inputs are fixed. -/
noncomputable def sacramentoPercolation
    (atSaturation upperFreeFraction multiplier exponent lowerWater lowerCapacity : ℝ) : ℝ :=
  atSaturation * (1 + multiplier * (lowerWater / lowerCapacity) ^ exponent) * upperFreeFraction

/-- For positive parameters and a fixed positive upper free-storage
fraction, the printed Eq. (4d) gives greater percolation at a wetter
lower store. -/
theorem printed_sacramento_percolation_increases
    (atSaturation upperFreeFraction multiplier exponent lowerCapacity lower₁ lower₂ : ℝ)
    (hq : 0 < atSaturation) (hu : 0 < upperFreeFraction) (hm : 0 < multiplier)
    (he : 0 < exponent) (hc : 0 < lowerCapacity) (hl : 0 ≤ lower₁) (hlt : lower₁ < lower₂) :
    sacramentoPercolation atSaturation upperFreeFraction multiplier exponent lower₁ lowerCapacity <
      sacramentoPercolation atSaturation upperFreeFraction multiplier exponent lower₂ lowerCapacity := by
  have hpow := Real.rpow_lt_rpow (div_nonneg hl hc.le)
    ((div_lt_div_iff_of_pos_right hc).2 hlt) he
  unfold sacramentoPercolation
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (add_lt_add_left (mul_lt_mul_of_pos_left hpow hm) 1) hq) hu

/-- Eq. (12h) with the sign displayed in the version of record. -/
noncomputable def printedOverflowFactor
    (storage capacity smoothing offset : ℝ) : ℝ :=
  1 / (1 + Real.exp ((storage - capacity - smoothing * offset) / smoothing))

theorem printed_overflow_factor_decreases
    (capacity smoothing offset storage₁ storage₂ : ℝ)
    (hw : 0 < smoothing) (hs : storage₁ < storage₂) :
    printedOverflowFactor storage₂ capacity smoothing offset <
      printedOverflowFactor storage₁ capacity smoothing offset := by
  have he : Real.exp ((storage₁ - capacity - smoothing * offset) / smoothing) <
      Real.exp ((storage₂ - capacity - smoothing * offset) / smoothing) := by
    rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right hw]
    linarith
  unfold printedOverflowFactor
  exact div_lt_div_of_pos_left (by norm_num) (by positivity) (add_lt_add_left he 1)

/-- The source's RMSE objective and NSE score order candidates in reverse
order on the same positive-variance record. -/
theorem equations_14_and_15_order {Day : Type*} [Fintype Day]
    (sim₁ sim₂ obs : Day → ℝ) (hvar : 0 < GeoLean.Statistics.ForecastEfficiency.variance obs) :
    let rmse := fun sim => Real.sqrt (GeoLean.Statistics.ForecastEfficiency.mse sim obs)
    GeoLean.Statistics.ForecastEfficiency.nse sim₁ obs ≤
      GeoLean.Statistics.ForecastEfficiency.nse sim₂ obs ↔ rmse sim₂ ≤ rmse sim₁ := by
  open GeoLean.Statistics.ForecastEfficiency in
  have hm : 0 ≤ mse sim₁ obs :=
    Finset.expect_nonneg (fun i _ => sq_nonneg (sim₁ i - obs i))
  dsimp only
  rw [GeoLean.Statistics.EfficiencyOptimization.nse_orders_mse sim₁ sim₂ obs hvar,
    Real.sqrt_le_sqrt_iff hm]

end GeoLean.Hydrology.Clark2008FUSE
