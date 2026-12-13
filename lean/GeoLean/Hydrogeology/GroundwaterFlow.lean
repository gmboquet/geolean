import Mathlib.Tactic

/-! # Head, density contrasts, and entry pressures in porous media -/

namespace GeoLean.Geochemistry.ReactiveReservoirBalance

/-- Darcy flux follows the drop of hydraulic potential for a face of
    nonnegative transmissibility. The same potential and flux basis must be
    used on both sides of the face law. -/
theorem darcy_face_dissipation (transmissibility upstreamPotential downstreamPotential flux : ℚ)
    (nonnegative : 0 ≤ transmissibility)
    (darcy : flux = transmissibility * (upstreamPotential - downstreamPotential)) :
    0 ≤ flux * (upstreamPotential - downstreamPotential) := by
  rw [darcy, mul_assoc, ← sq]
  exact mul_nonneg nonnegative (sq_nonneg _)

#print axioms darcy_face_dissipation

end GeoLean.Geochemistry.ReactiveReservoirBalance

namespace GeoLean.Geochemistry.XiaoTransportChecks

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

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.XiaoCarbonateDomains

/-- Xiao et al., IPTC 16579, p. 7, Fig. 10. The sharp static interface used
for comparison with the diffuse mixing zone has pressure continuity, a common
atmospheric pressure at both free surfaces, and two constant fluid densities.
Depth is measured down from sea level and head up from sea level. -/
theorem sharp_interface_from_hydrostatics
    (atmosphere g fresh salt head depth interfacePressure : ℝ)
    (gravity : 0 < g) (contrast : fresh < salt)
    (freshColumn : interfacePressure = atmosphere + fresh*g*(head+depth))
    (saltColumn : interfacePressure = atmosphere + salt*g*depth) :
    depth = fresh*head/(salt-fresh) := by
  have h : g * (depth * (salt-fresh) - fresh*head) = 0 := by
    linarith only [freshColumn, saltColumn]
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr contrast))).2
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (ne_of_gt gravity))

#print axioms sharp_interface_from_hydrostatics

end GeoLean.Geochemistry.XiaoCarbonateDomains

namespace GeoLean.Hydrogeology.GroundwaterFlow

alias geothermal_density_drives_flow :=
  GeoLean.Geochemistry.XiaoTransportChecks.geothermal_density_drives_flow
alias salinity_can_offset_buoyancy :=
  GeoLean.Geochemistry.XiaoTransportChecks.salinity_can_offset_buoyancy
alias series_connection_transmissibility :=
  GeoLean.Geochemistry.XiaoTransportChecks.series_connection_transmissibility
alias capillary_entry_blocks_gas :=
  GeoLean.Geochemistry.XiaoTransportChecks.capillary_entry_blocks_gas

alias sharp_interface_from_hydrostatics :=
  GeoLean.Geochemistry.XiaoCarbonateDomains.sharp_interface_from_hydrostatics

end GeoLean.Hydrogeology.GroundwaterFlow
