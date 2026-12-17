import Mathlib
import GeoLean.Numerics.SignedIntervalScale

/-!
# Conservative clipped phase budgets

The heat in this discrete model is measured relative to solid at the
transition temperature. Dividing by positive latent heat expresses it
in mass units. The resulting equilibrium liquid mass is clipped at zero
and at total water. The complementary mass stays solid. A retention
capacity splits liquid into storage and export after phase equilibrium.

The algebra below applies to a well-mixed compartment on one support.
Endpoint results apply to an admitted box of masses and normalized
enthalpy. The physical model still supplies the forcing, opening
state, latent heat and retention law.
-/

namespace GeoLean.Physics.ClippedPhaseBudget

def positivePart (x : ℝ) : ℝ :=
  max 0 x

theorem positivePart_nonneg (x : ℝ) : 0 ≤ positivePart x :=
  le_max_left _ _

theorem positivePart_of_nonneg {x : ℝ} (hx : 0 ≤ x) : positivePart x = x :=
  max_eq_right hx

theorem positivePart_of_nonpos {x : ℝ} (hx : x ≤ 0) : positivePart x = 0 :=
  max_eq_left hx

theorem positivePart_mono {x y : ℝ} (hxy : x ≤ y) :
    positivePart x ≤ positivePart y :=
  max_le_max le_rfl hxy

def phaseLiquid (water normalizedEnthalpy : ℝ) : ℝ :=
  min water (positivePart normalizedEnthalpy)

def phaseSolid (water normalizedEnthalpy : ℝ) : ℝ :=
  water - phaseLiquid water normalizedEnthalpy

/-- The formulation used to clip the native normalized liquid amount. -/
theorem phaseLiquid_eq_native {water thermalLiquid : ℝ} (hw : 0 ≤ water) :
    phaseLiquid water thermalLiquid =
      if thermalLiquid < 0 then 0 else min thermalLiquid water := by
  by_cases h : thermalLiquid < 0
  · rw [if_pos h, phaseLiquid, positivePart_of_nonpos h.le, min_eq_right hw]
  · rw [if_neg h, phaseLiquid, positivePart_of_nonneg (le_of_not_gt h),
      min_comm water thermalLiquid]

theorem phaseLiquid_nonneg {water heat : ℝ} (hw : 0 ≤ water) :
    0 ≤ phaseLiquid water heat :=
  le_min hw (positivePart_nonneg heat)

theorem phaseLiquid_le_water (water heat : ℝ) : phaseLiquid water heat ≤ water :=
  min_le_left _ _

/-- This equivalent solid balance keeps the dependence on total water explicit. -/
theorem phaseSolid_eq_positivePart (water heat : ℝ) :
    phaseSolid water heat = positivePart (water - positivePart heat) := by
  unfold phaseSolid phaseLiquid
  by_cases h : water ≤ positivePart heat
  · rw [min_eq_left h, sub_self, positivePart_of_nonpos (sub_nonpos.mpr h)]
  · have h' : positivePart heat ≤ water := le_of_not_ge h
    rw [min_eq_right h', positivePart_of_nonneg (sub_nonneg.mpr h')]

theorem phaseSolid_nonneg (water heat : ℝ) : 0 ≤ phaseSolid water heat :=
  sub_nonneg.mpr (phaseLiquid_le_water water heat)

theorem phase_mass_conservation (water heat : ℝ) :
    phaseSolid water heat + phaseLiquid water heat = water := by
  unfold phaseSolid
  ring

theorem phaseLiquid_mono {water₁ water₂ heat₁ heat₂ : ℝ}
    (hw : water₁ ≤ water₂) (hh : heat₁ ≤ heat₂) :
    phaseLiquid water₁ heat₁ ≤ phaseLiquid water₂ heat₂ :=
  min_le_min hw (positivePart_mono hh)

theorem phaseSolid_mono_water_antitone_heat {water₁ water₂ heat₁ heat₂ : ℝ}
    (hw : water₁ ≤ water₂) (hh : heat₂ ≤ heat₁) :
    phaseSolid water₁ heat₁ ≤ phaseSolid water₂ heat₂ := by
  simp only [phaseSolid_eq_positivePart]
  exact positivePart_mono (sub_le_sub hw (positivePart_mono hh))

theorem phaseLiquid_endpoint_enclosure {waterLo water waterHi heatLo heat heatHi : ℝ}
    (hwl : waterLo ≤ water) (hwu : water ≤ waterHi)
    (hhl : heatLo ≤ heat) (hhu : heat ≤ heatHi) :
    phaseLiquid waterLo heatLo ≤ phaseLiquid water heat ∧
      phaseLiquid water heat ≤ phaseLiquid waterHi heatHi :=
  ⟨phaseLiquid_mono hwl hhl, phaseLiquid_mono hwu hhu⟩

theorem phaseSolid_endpoint_enclosure {waterLo water waterHi heatLo heat heatHi : ℝ}
    (hwl : waterLo ≤ water) (hwu : water ≤ waterHi)
    (hhl : heatLo ≤ heat) (hhu : heat ≤ heatHi) :
    phaseSolid waterLo heatHi ≤ phaseSolid water heat ∧
      phaseSolid water heat ≤ phaseSolid waterHi heatLo :=
  ⟨phaseSolid_mono_water_antitone_heat hwl hhu, phaseSolid_mono_water_antitone_heat hwu hhl⟩

/-- The argument of the signed transfers is the net heat change in mass units. -/
def melt (availableSolid massEquivalentHeat : ℝ) : ℝ :=
  min availableSolid (positivePart massEquivalentHeat)

def refreeze (availableLiquid massEquivalentHeat : ℝ) : ℝ :=
  min availableLiquid (positivePart (-massEquivalentHeat))

theorem melt_nonneg {ice t : ℝ} (hi : 0 ≤ ice) : 0 ≤ melt ice t :=
  le_min hi (positivePart_nonneg t)

theorem refreeze_nonneg {liquid t : ℝ} (hl : 0 ≤ liquid) : 0 ≤ refreeze liquid t :=
  le_min hl (positivePart_nonneg (-t))

theorem melt_le_available (ice t : ℝ) : melt ice t ≤ ice :=
  min_le_left _ _

theorem refreeze_le_available (liquid t : ℝ) : refreeze liquid t ≤ liquid :=
  min_le_left _ _

theorem melt_eq_zero_of_nonpos {ice t : ℝ} (hi : 0 ≤ ice) (ht : t ≤ 0) :
    melt ice t = 0 := by
  rw [melt, positivePart_of_nonpos ht, min_eq_right hi]

theorem refreeze_eq_zero_of_nonneg {liquid t : ℝ} (hl : 0 ≤ liquid) (ht : 0 ≤ t) :
    refreeze liquid t = 0 := by
  rw [refreeze, positivePart_of_nonpos (neg_nonpos.mpr ht), min_eq_right hl]

theorem melt_endpoint_enclosure {iceLo ice iceHi tLo t tHi : ℝ}
    (hil : iceLo ≤ ice) (hiu : ice ≤ iceHi) (htl : tLo ≤ t) (htu : t ≤ tHi) :
    melt iceLo tLo ≤ melt ice t ∧ melt ice t ≤ melt iceHi tHi :=
  ⟨min_le_min hil (positivePart_mono htl), min_le_min hiu (positivePart_mono htu)⟩

theorem refreeze_endpoint_enclosure {liquidLo liquid liquidHi tLo t tHi : ℝ}
    (hll : liquidLo ≤ liquid) (hlu : liquid ≤ liquidHi) (htl : tLo ≤ t) (htu : t ≤ tHi) :
    refreeze liquidLo tHi ≤ refreeze liquid t ∧ refreeze liquid t ≤ refreeze liquidHi tLo :=
  ⟨min_le_min hll (positivePart_mono (neg_le_neg htu)),
    min_le_min hlu (positivePart_mono (neg_le_neg htl))⟩

/-- A clip of total enthalpy and a clip of the signed thermal change give the same phases. -/
theorem phaseLiquid_eq_opening_plus_transfers {ice liquid t : ℝ}
    (hi : 0 ≤ ice) (hl : 0 ≤ liquid) :
    phaseLiquid (ice + liquid) (liquid + t) = liquid + melt ice t - refreeze liquid t := by
  by_cases ht : 0 ≤ t
  · rw [phaseLiquid, positivePart_of_nonneg (add_nonneg hl ht),
      refreeze_eq_zero_of_nonneg hl ht, sub_zero, melt, positivePart_of_nonneg ht]
    by_cases hit : ice ≤ t
    · rw [min_eq_left (by linarith : ice + liquid ≤ liquid + t), min_eq_left hit]
      ring
    · have hti : t ≤ ice := le_of_not_ge hit
      rw [min_eq_right (by linarith : liquid + t ≤ ice + liquid), min_eq_right hti]
  · have htn : t ≤ 0 := (lt_of_not_ge ht).le
    rw [phaseLiquid, melt_eq_zero_of_nonpos hi htn, add_zero, refreeze,
      positivePart_of_nonneg (neg_nonneg.mpr htn)]
    by_cases hlt : liquid ≤ -t
    · rw [positivePart_of_nonpos (by linarith : liquid + t ≤ 0),
        min_eq_right (add_nonneg hi hl), min_eq_left hlt, sub_self]
    · have htl : -t ≤ liquid := le_of_not_ge hlt
      rw [positivePart_of_nonneg (by linarith : 0 ≤ liquid + t),
        min_eq_right (by linarith : liquid + t ≤ ice + liquid), min_eq_right htl]
      ring

theorem phaseSolid_eq_opening_minus_melt_plus_refreeze {ice liquid t : ℝ}
    (hi : 0 ≤ ice) (hl : 0 ≤ liquid) :
    phaseSolid (ice + liquid) (liquid + t) = ice - melt ice t + refreeze liquid t := by
  rw [phaseSolid, phaseLiquid_eq_opening_plus_transfers hi hl]
  ring

/-- The positive and negative phase changes recorded by the native witness. -/
theorem phaseChange_witness {ice liquid t : ℝ} (hi : 0 ≤ ice) (hl : 0 ≤ liquid) :
    positivePart (phaseLiquid (ice + liquid) (liquid + t) - liquid) = melt ice t ∧
      positivePart (liquid - phaseLiquid (ice + liquid) (liquid + t)) = refreeze liquid t := by
  rw [phaseLiquid_eq_opening_plus_transfers hi hl]
  by_cases ht : 0 ≤ t
  · rw [refreeze_eq_zero_of_nonneg hl ht, sub_zero]
    have first : liquid + melt ice t - liquid = melt ice t := by ring
    have second : liquid - (liquid + melt ice t) = -melt ice t := by ring
    rw [first, second, positivePart_of_nonneg (melt_nonneg hi),
      positivePart_of_nonpos (neg_nonpos.mpr (melt_nonneg hi))]
    exact ⟨rfl, rfl⟩
  · rw [melt_eq_zero_of_nonpos hi (lt_of_not_ge ht).le, add_zero]
    have first : liquid - refreeze liquid t - liquid = -refreeze liquid t := by ring
    have second : liquid - (liquid - refreeze liquid t) = refreeze liquid t := by ring
    rw [first, second, positivePart_of_nonpos (neg_nonpos.mpr (refreeze_nonneg hl)),
      positivePart_of_nonneg (refreeze_nonneg hl)]
    exact ⟨rfl, rfl⟩

theorem normalized_enthalpy (latent liquid cold netHeat : ℝ) (hlatent : 0 < latent) :
    (latent * liquid - cold + netHeat) / latent = liquid + (netHeat - cold) / latent := by
  field_simp [ne_of_gt hlatent] <;> ring

/-- The native energy ledger yields the signed change used in the endpoint enclosure. -/
theorem phaseLiquid_enthalpy_eq_transfers {ice liquid latent cold netHeat : ℝ}
    (hi : 0 ≤ ice) (hl : 0 ≤ liquid) (hlatent : 0 < latent) :
    phaseLiquid (ice + liquid) ((latent * liquid - cold + netHeat) / latent) =
      liquid + melt ice ((netHeat - cold) / latent) -
        refreeze liquid ((netHeat - cold) / latent) := by
  rw [normalized_enthalpy latent liquid cold netHeat hlatent]
  exact phaseLiquid_eq_opening_plus_transfers hi hl

def retainedLiquid (liquid capacity : ℝ) : ℝ :=
  min liquid capacity

def drainedLiquid (liquid capacity : ℝ) : ℝ :=
  liquid - retainedLiquid liquid capacity

theorem retainedLiquid_nonneg {liquid capacity : ℝ}
    (hl : 0 ≤ liquid) (hc : 0 ≤ capacity) : 0 ≤ retainedLiquid liquid capacity :=
  le_min hl hc

theorem drainedLiquid_eq_positivePart (liquid capacity : ℝ) :
    drainedLiquid liquid capacity = positivePart (liquid - capacity) := by
  unfold drainedLiquid retainedLiquid
  by_cases h : liquid ≤ capacity
  · rw [min_eq_left h, sub_self, positivePart_of_nonpos (sub_nonpos.mpr h)]
  · have h' : capacity ≤ liquid := le_of_not_ge h
    rw [min_eq_right h', positivePart_of_nonneg (sub_nonneg.mpr h')]

theorem drainedLiquid_nonneg (liquid capacity : ℝ) : 0 ≤ drainedLiquid liquid capacity := by
  rw [drainedLiquid_eq_positivePart]
  exact positivePart_nonneg _

theorem retention_partition (liquid capacity : ℝ) :
    retainedLiquid liquid capacity + drainedLiquid liquid capacity = liquid := by
  unfold drainedLiquid
  ring

theorem retainedLiquid_endpoint_enclosure {liquidLo liquid liquidHi capacityLo capacity capacityHi : ℝ}
    (hll : liquidLo ≤ liquid) (hlu : liquid ≤ liquidHi) (hcl : capacityLo ≤ capacity)
    (hcu : capacity ≤ capacityHi) :
    retainedLiquid liquidLo capacityLo ≤ retainedLiquid liquid capacity ∧
      retainedLiquid liquid capacity ≤ retainedLiquid liquidHi capacityHi :=
  ⟨min_le_min hll hcl, min_le_min hlu hcu⟩

theorem drainedLiquid_endpoint_enclosure {liquidLo liquid liquidHi capacityLo capacity capacityHi : ℝ}
    (hll : liquidLo ≤ liquid) (hlu : liquid ≤ liquidHi) (hcl : capacityLo ≤ capacity)
    (hcu : capacity ≤ capacityHi) :
    drainedLiquid liquidLo capacityHi ≤ drainedLiquid liquid capacity ∧
      drainedLiquid liquid capacity ≤ drainedLiquid liquidHi capacityLo := by
  simp only [drainedLiquid_eq_positivePart]
  exact ⟨positivePart_mono (sub_le_sub hll hcu), positivePart_mono (sub_le_sub hlu hcl)⟩

theorem retention_capacity_endpoint_enclosure {rLo r rHi iceLo ice iceHi : ℝ}
    (hr₀ : 0 ≤ rLo) (hi₀ : 0 ≤ iceLo) (hrl : rLo ≤ r) (hru : r ≤ rHi)
    (hil : iceLo ≤ ice) (hiu : ice ≤ iceHi) :
    rLo * iceLo ≤ r * ice ∧ r * ice ≤ rHi * iceHi :=
  ⟨mul_le_mul hrl hil hi₀ (hr₀.trans hrl), mul_le_mul hru hiu (hi₀.trans hil) ((hr₀.trans hrl).trans hru)⟩

/-- Stationary mass plus the retained part of the mobile phase shares a single capacity. -/
theorem stationary_add_retained_eq_min (stationary mobile retention : ℝ) :
    stationary + retainedLiquid mobile (retention * stationary) =
      min (stationary + mobile) ((1 + retention) * stationary) := by
  unfold retainedLiquid
  by_cases h : mobile ≤ retention * stationary
  · have htotal : stationary + mobile ≤ (1 + retention) * stationary := calc
      stationary + mobile ≤ stationary + retention * stationary := add_le_add_left h _
      _ = (1 + retention) * stationary := by ring
    rw [min_eq_left h, min_eq_left htotal]
  · have h' : retention * stationary ≤ mobile := le_of_not_ge h
    have hcap : (1 + retention) * stationary ≤ stationary + mobile := calc
      (1 + retention) * stationary = stationary + retention * stationary := by ring
      _ ≤ stationary + mobile := add_le_add_left h' _
    rw [min_eq_right h', min_eq_right hcap]

/-- Mass left in the solid phase and in the pore storage after equilibrium. -/
def retainedPhaseMass (total heat retention : ℝ) : ℝ :=
  phaseSolid total heat +
    retainedLiquid (phaseLiquid total heat) (retention * phaseSolid total heat)

theorem retainedPhaseMass_eq_min (total heat retention : ℝ) :
    retainedPhaseMass total heat retention =
      min total ((1 + retention) * phaseSolid total heat) := by
  rw [retainedPhaseMass, stationary_add_retained_eq_min, phase_mass_conservation]

/-- Endpoints when total mass, stationary mass and retention each range over a box. -/
theorem retainedPhaseMass_endpoint_enclosure
    {totalLo total totalHi heat solidLo solidHi rLo r rHi : ℝ}
    (solidNonnegative : 0 ≤ solidLo) (retentionNonnegative : 0 ≤ rLo)
    (totalFloor : totalLo ≤ total) (totalCeiling : total ≤ totalHi)
    (solidFloor : solidLo ≤ phaseSolid total heat) (solidCeiling : phaseSolid total heat ≤ solidHi)
    (retentionFloor : rLo ≤ r) (retentionCeiling : r ≤ rHi) :
    min totalLo ((1 + rLo) * solidLo) ≤ retainedPhaseMass total heat r ∧
      retainedPhaseMass total heat r ≤ min totalHi ((1 + rHi) * solidHi) := by
  have hcoef : 0 ≤ 1 + rLo := add_nonneg zero_le_one retentionNonnegative
  obtain ⟨lower, upper⟩ := retention_capacity_endpoint_enclosure hcoef solidNonnegative
    (add_le_add_left retentionFloor 1) (add_le_add_left retentionCeiling 1) solidFloor solidCeiling
  rw [retainedPhaseMass_eq_min]
  exact ⟨min_le_min totalFloor lower, min_le_min totalCeiling upper⟩

/-- Intersect the linked capacity image with an independently obtained mass interval. -/
theorem retainedPhaseMass_intersection_enclosure
    {totalLo total totalHi heat solidLo solidHi rLo r rHi massLo massHi : ℝ}
    (solidNonnegative : 0 ≤ solidLo) (retentionNonnegative : 0 ≤ rLo)
    (totalFloor : totalLo ≤ total) (totalCeiling : total ≤ totalHi)
    (solidFloor : solidLo ≤ phaseSolid total heat) (solidCeiling : phaseSolid total heat ≤ solidHi)
    (retentionFloor : rLo ≤ r) (retentionCeiling : r ≤ rHi)
    (massFloor : massLo ≤ retainedPhaseMass total heat r)
    (massCeiling : retainedPhaseMass total heat r ≤ massHi) :
    max massLo (min totalLo ((1 + rLo) * solidLo)) ≤ retainedPhaseMass total heat r ∧
      retainedPhaseMass total heat r ≤ min massHi (min totalHi ((1 + rHi) * solidHi)) := by
  obtain ⟨lower, upper⟩ := retainedPhaseMass_endpoint_enclosure solidNonnegative retentionNonnegative
    totalFloor totalCeiling solidFloor solidCeiling retentionFloor retentionCeiling
  exact ⟨max_le massFloor lower, le_min massCeiling upper⟩

/-- Dividing the intersected band by positive density reverses its density endpoints. -/
theorem retainedPhaseMass_quotient_enclosure
    {totalLo total totalHi heat solidLo solidHi rLo r rHi massLo massHi
      densityLo density densityHi : ℝ}
    (totalNonnegative : 0 ≤ totalLo) (solidNonnegative : 0 ≤ solidLo) (retentionNonnegative : 0 ≤ rLo)
    (totalFloor : totalLo ≤ total) (totalCeiling : total ≤ totalHi)
    (solidFloor : solidLo ≤ phaseSolid total heat) (solidCeiling : phaseSolid total heat ≤ solidHi)
    (retentionFloor : rLo ≤ r) (retentionCeiling : r ≤ rHi)
    (massFloor : massLo ≤ retainedPhaseMass total heat r)
    (massCeiling : retainedPhaseMass total heat r ≤ massHi)
    (densityPositive : 0 < densityLo) (densityFloor : densityLo ≤ density) (densityCeiling : density ≤ densityHi) :
    max massLo (min totalLo ((1 + rLo) * solidLo)) / densityHi ≤ retainedPhaseMass total heat r / density ∧
      retainedPhaseMass total heat r / density ≤ min massHi (min totalHi ((1 + rHi) * solidHi)) / densityLo := by
  obtain ⟨lower, upper⟩ := retainedPhaseMass_intersection_enclosure solidNonnegative retentionNonnegative
    totalFloor totalCeiling solidFloor solidCeiling retentionFloor retentionCeiling massFloor massCeiling
  have hcoef : 0 ≤ 1 + rLo := add_nonneg zero_le_one retentionNonnegative
  have hmass : 0 ≤ max massLo (min totalLo ((1 + rLo) * solidLo)) :=
    (le_min totalNonnegative (mul_nonneg hcoef solidNonnegative)).trans (le_max_right _ _)
  exact GeoLean.Numerics.SignedIntervalScale.quotient_bound hmass lower upper
    densityPositive densityFloor densityCeiling

/-- A sharper drainage expression in which available ice controls both clipping and retention. -/
def linkedDrain (ice liquid t retention : ℝ) : ℝ :=
  positivePart (min (ice + liquid) (liquid + t - retention * (ice - t)))

theorem linkedDrain_at_full_melt {ice liquid t retention : ℝ}
    (hr : 0 ≤ retention) (ht : ice ≤ t) :
    linkedDrain ice liquid t retention = positivePart (ice + liquid) := by
  have hmul := mul_nonpos_of_nonneg_of_nonpos hr (sub_nonpos.mpr ht)
  rw [linkedDrain, min_eq_left (by linarith : ice + liquid ≤ liquid + t - retention * (ice - t))]

theorem linkedDrain_below_full_melt {ice liquid t retention : ℝ}
    (hr : 0 ≤ retention) (ht : t ≤ ice) :
    linkedDrain ice liquid t retention = positivePart (liquid + t - retention * (ice - t)) := by
  have hmul := mul_nonneg hr (sub_nonneg.mpr ht)
  rw [linkedDrain, min_eq_right (by linarith : liquid + t - retention * (ice - t) ≤ ice + liquid)]

theorem drainedLiquid_eq_linkedDrain {ice liquid t retention : ℝ}
    (hi : 0 ≤ ice) (hl : 0 ≤ liquid) (hr : 0 ≤ retention) :
    drainedLiquid (phaseLiquid (ice + liquid) (liquid + t))
        (retention * phaseSolid (ice + liquid) (liquid + t)) =
      linkedDrain ice liquid t retention := by
  rw [drainedLiquid_eq_positivePart]
  by_cases hit : ice ≤ t
  · have hl' : phaseLiquid (ice + liquid) (liquid + t) = ice + liquid := by
      rw [phaseLiquid, positivePart_of_nonneg (add_nonneg hl (hi.trans hit)),
        min_eq_left (by linarith : ice + liquid ≤ liquid + t)]
    have hi' : phaseSolid (ice + liquid) (liquid + t) = 0 := by
      rw [phaseSolid, hl', sub_self]
    rw [hl', hi', mul_zero, sub_zero, linkedDrain_at_full_melt hr hit]
  · have hti : t ≤ ice := le_of_not_ge hit
    rw [linkedDrain_below_full_melt hr hti]
    by_cases htl : t ≤ -liquid
    · have hl' : phaseLiquid (ice + liquid) (liquid + t) = 0 := by
        rw [phaseLiquid, positivePart_of_nonpos (by linarith : liquid + t ≤ 0),
          min_eq_right (add_nonneg hi hl)]
      have hi' : phaseSolid (ice + liquid) (liquid + t) = ice + liquid := by
        rw [phaseSolid, hl', sub_zero]
      have hmul := mul_nonneg hr (sub_nonneg.mpr hti)
      rw [hl', hi', positivePart_of_nonpos (sub_nonpos.mpr (mul_nonneg hr (add_nonneg hi hl))),
        positivePart_of_nonpos (by linarith : liquid + t - retention * (ice - t) ≤ 0)]
    · have hlt : -liquid ≤ t := le_of_not_ge htl
      have hl' : phaseLiquid (ice + liquid) (liquid + t) = liquid + t := by
        rw [phaseLiquid, positivePart_of_nonneg (by linarith : 0 ≤ liquid + t),
          min_eq_right (by linarith : liquid + t ≤ ice + liquid)]
      have hi' : phaseSolid (ice + liquid) (liquid + t) = ice - t := by
        rw [phaseSolid, hl']
        ring
      rw [hl', hi']

theorem linkedDrain_increases_until_full_melt {ice₁ ice₂ liquid t retention : ℝ}
    (hr : 0 ≤ retention) (hi : ice₁ ≤ ice₂) (ht : ice₂ ≤ t) :
    linkedDrain ice₁ liquid t retention ≤ linkedDrain ice₂ liquid t retention := by
  rw [linkedDrain_at_full_melt hr (hi.trans ht), linkedDrain_at_full_melt hr ht]
  exact positivePart_mono (add_le_add_right hi liquid)

theorem linkedDrain_decreases_after_full_melt {ice₁ ice₂ liquid t retention : ℝ}
    (hr : 0 ≤ retention) (ht : t ≤ ice₁) (hi : ice₁ ≤ ice₂) :
    linkedDrain ice₂ liquid t retention ≤ linkedDrain ice₁ liquid t retention := by
  rw [linkedDrain_below_full_melt hr (ht.trans hi), linkedDrain_below_full_melt hr ht]
  exact positivePart_mono (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hi t) hr) (liquid + t))

/-- Use both solid-mass endpoints for the minimum and the clipped melt threshold for the maximum. -/
theorem linkedDrain_ice_extrema {iceLo ice iceHi liquid t retention : ℝ}
    (hr : 0 ≤ retention) (hil : iceLo ≤ ice) (hiu : ice ≤ iceHi) :
    min (linkedDrain iceLo liquid t retention) (linkedDrain iceHi liquid t retention) ≤
        linkedDrain ice liquid t retention ∧
      linkedDrain ice liquid t retention ≤
        linkedDrain (min iceHi (max iceLo t)) liquid t retention := by
  constructor
  · by_cases ht : ice ≤ t
    · exact (min_le_left _ _).trans (linkedDrain_increases_until_full_melt hr hil ht)
    · exact (min_le_right _ _).trans (linkedDrain_decreases_after_full_melt hr (le_of_not_ge ht) hiu)
  · by_cases htl : t ≤ iceLo
    · rw [max_eq_left htl, min_eq_right (hil.trans hiu)]
      exact linkedDrain_decreases_after_full_melt hr htl hil
    · have hlt : iceLo ≤ t := le_of_not_ge htl
      rw [max_eq_right hlt]
      by_cases hht : iceHi ≤ t
      · rw [min_eq_left hht]
        exact linkedDrain_increases_until_full_melt hr hiu hht
      · rw [min_eq_right (le_of_not_ge hht)]
        by_cases hit : ice ≤ t
        · exact linkedDrain_increases_until_full_melt hr hit le_rfl
        · exact linkedDrain_decreases_after_full_melt hr le_rfl (le_of_not_ge hit)

theorem linkedDrain_mono_liquid_heat {ice liquid₁ liquid₂ t₁ t₂ retention : ℝ}
    (hr : 0 ≤ retention) (hl : liquid₁ ≤ liquid₂) (ht : t₁ ≤ t₂) :
    linkedDrain ice liquid₁ t₁ retention ≤ linkedDrain ice liquid₂ t₂ retention :=
  positivePart_mono (min_le_min (add_le_add_left hl ice)
    (sub_le_sub (add_le_add hl ht) (mul_le_mul_of_nonneg_left (sub_le_sub_left ht ice) hr)))

theorem linkedDrain_antitone_retention {ice liquid t r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) :
    linkedDrain ice liquid t r₂ ≤ linkedDrain ice liquid t r₁ := by
  have hr₂ := hr₁.trans hr
  by_cases hit : ice ≤ t
  · rw [linkedDrain_at_full_melt hr₂ hit, linkedDrain_at_full_melt hr₁ hit]
  · have hti : t ≤ ice := le_of_not_ge hit
    rw [linkedDrain_below_full_melt hr₂ hti, linkedDrain_below_full_melt hr₁ hti]
    exact positivePart_mono (sub_le_sub_left
      (mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hti)) (liquid + t))

/-- These are the linked bounds used when a box admits uncertainty in all four arguments. -/
theorem linkedDrain_endpoint_enclosure
    {iceLo ice iceHi liquidLo liquid liquidHi tLo t tHi rLo r rHi : ℝ}
    (hil : iceLo ≤ ice) (hiu : ice ≤ iceHi)
    (hll : liquidLo ≤ liquid) (hlu : liquid ≤ liquidHi)
    (htl : tLo ≤ t) (htu : t ≤ tHi)
    (hr0 : 0 ≤ rLo) (hrl : rLo ≤ r) (hru : r ≤ rHi) :
    min (linkedDrain iceLo liquidLo tLo rHi) (linkedDrain iceHi liquidLo tLo rHi) ≤
        linkedDrain ice liquid t r ∧
      linkedDrain ice liquid t r ≤
        linkedDrain (min iceHi (max iceLo tHi)) liquidHi tHi rLo := by
  have hr := hr0.trans hrl
  have hrHi := hr.trans hru
  constructor
  · exact (linkedDrain_ice_extrema (liquid := liquidLo) (t := tLo) hrHi hil hiu).1.trans
      ((linkedDrain_mono_liquid_heat hrHi hll htl).trans (linkedDrain_antitone_retention hr hru))
  · exact (linkedDrain_mono_liquid_heat hr hlu htu).trans
      ((linkedDrain_antitone_retention hr0 hrl).trans
        (linkedDrain_ice_extrema (liquid := liquidHi) (t := tHi) hr0 hil hiu).2)

theorem retainedLiquid_le_fraction_of_total {ice liquid retention : ℝ}
    (hr : 0 ≤ retention) :
    retainedLiquid liquid (retention * ice) ≤ retention * (ice + liquid) / (1 + retention) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 + retention)).2
  have hLiquid : retainedLiquid liquid (retention * ice) ≤ liquid := min_le_left _ _
  have hCap : retainedLiquid liquid (retention * ice) ≤ retention * ice := min_le_right _ _
  calc
    retainedLiquid liquid (retention * ice) * (1 + retention) =
        retainedLiquid liquid (retention * ice) + retention * retainedLiquid liquid (retention * ice) := by ring
    _ ≤ retention * ice + retention * liquid := add_le_add hCap (mul_le_mul_of_nonneg_left hLiquid hr)
    _ = retention * (ice + liquid) := by ring

theorem positivePart_difference_le {x y : ℝ} (h : y ≤ x) :
    positivePart x - positivePart y ≤ x - y := by
  apply sub_le_iff_le_add.mpr
  apply max_le
  · exact add_nonneg (sub_nonneg.mpr h) (positivePart_nonneg y)
  · have hy : y ≤ positivePart y := le_max_right _ _
    linarith

/-- Solid input can increase while its complementary rain contribution to snow decreases. -/
theorem contacted_water_mono_solid {s₁ s₂ beforeContact fraction : ℝ}
    (hs : s₁ ≤ s₂) (hf0 : 0 ≤ fraction) (hf1 : fraction ≤ 1) :
    s₁ + fraction * positivePart (beforeContact - s₁) ≤
      s₂ + fraction * positivePart (beforeContact - s₂) := by
  have hdrop : positivePart (beforeContact - s₁) - positivePart (beforeContact - s₂) ≤ s₂ - s₁ := by
    have hsub := positivePart_difference_le (sub_le_sub_left hs beforeContact)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdrop hf0
  have hcap := mul_le_mul_of_nonneg_right hf1 (sub_nonneg.mpr hs)
  rw [mul_sub] at hmul
  linarith only [hmul, hcap]

theorem phase_and_retention_conservation (water heat capacity : ℝ) :
    phaseSolid water heat + retainedLiquid (phaseLiquid water heat) capacity +
      drainedLiquid (phaseLiquid water heat) capacity = water := by
  rw [add_assoc, retention_partition, phase_mass_conservation]

/-- Opening ice, liquid and canopy stores balance the closing stores and exports. -/
theorem water_balance_with_canopy
    (openingIce openingLiquid openingCanopy snowfall rainfall sublimation throughfall
      contacted canopyEvaporation heat capacity : ℝ) :
    let water := openingIce + snowfall - sublimation + (openingLiquid + contacted)
    let closingCanopy := openingCanopy + rainfall - throughfall - canopyEvaporation
    let bypass := throughfall - contacted
    phaseSolid water heat + retainedLiquid (phaseLiquid water heat) capacity +
      drainedLiquid (phaseLiquid water heat) capacity + closingCanopy +
      bypass + sublimation + canopyEvaporation =
        openingIce + openingLiquid + openingCanopy + snowfall + rainfall := by
  dsimp only
  rw [phase_and_retention_conservation]
  ring

/-- An empty pack carries no cold content. A nonempty solid phase can store negative enthalpy. -/
def remainingColdContent (solid energy : ℝ) : ℝ :=
  if 0 < solid then positivePart (-energy) else 0

theorem remainingColdContent_eq_native (solid energy : ℝ) :
    remainingColdContent solid energy = if energy < 0 ∧ 0 < solid then -energy else 0 := by
  by_cases hs : 0 < solid
  · by_cases he : energy < 0
    · simp [remainingColdContent, hs, he, positivePart_of_nonneg (neg_nonneg.mpr he.le)]
    · simp [remainingColdContent, hs, he, positivePart_of_nonpos (neg_nonpos.mpr (le_of_not_gt he))]
  · simp [remainingColdContent, hs]

theorem remainingColdContent_endpoint_enclosure {iceLo ice iceHi energyLo energy energyHi : ℝ}
    (hil : iceLo ≤ ice) (hiu : ice ≤ iceHi)
    (hel : energyLo ≤ energy) (heu : energy ≤ energyHi) :
    (if 0 < iceLo then positivePart (-energyHi) else 0) ≤ remainingColdContent ice energy ∧
      remainingColdContent ice energy ≤ (if 0 < iceHi then positivePart (-energyLo) else 0) := by
  constructor
  · by_cases h : 0 < iceLo
    · rw [if_pos h, remainingColdContent, if_pos (lt_of_lt_of_le h hil)]
      exact positivePart_mono (neg_le_neg heu)
    · rw [if_neg h, remainingColdContent]
      split_ifs
      · exact positivePart_nonneg _
      · exact le_rfl
  · by_cases h : 0 < ice
    · rw [remainingColdContent, if_pos h, if_pos (lt_of_lt_of_le h hiu)]
      exact positivePart_mono (neg_le_neg hel)
    · rw [remainingColdContent, if_neg h]
      split_ifs
      · exact positivePart_nonneg _
      · exact le_rfl

def excessHeat (latent energy liquid cold : ℝ) : ℝ :=
  energy - (latent * liquid - cold)

theorem empty_pack_excess (latent energy : ℝ) :
    let liquid := phaseLiquid 0 (energy / latent)
    let solid := phaseSolid 0 (energy / latent)
    excessHeat latent energy liquid (remainingColdContent solid energy) = energy := by
  have hl : phaseLiquid 0 (energy / latent) = 0 := min_eq_left (positivePart_nonneg _)
  simp [phaseSolid, hl, remainingColdContent, excessHeat]

/-- Retained enthalpy, exported liquid enthalpy and signed excess close the energy budget. -/
theorem energy_partition (latent energy liquid capacity cold : ℝ) :
    (latent * retainedLiquid liquid capacity - cold) +
      latent * drainedLiquid liquid capacity + excessHeat latent energy liquid cold = energy := by
  unfold drainedLiquid excessHeat
  ring

end GeoLean.Physics.ClippedPhaseBudget
