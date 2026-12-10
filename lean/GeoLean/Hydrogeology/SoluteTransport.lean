import Mathlib.Tactic

/-! # Groundwater solute mixing, diffusion, and retardation -/

namespace GeoLean.Geochemistry.XiaoTransportChecks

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

end GeoLean.Geochemistry.XiaoTransportChecks

namespace GeoLean.Geochemistry.XiaoTransportChapters

/-- Chapter 7, Table 7.2, p. 358. Conservative mixing with mass fraction f
of leaking brine (on water-solvent mass), before sorption or reaction.
The endmembers have identical H₃AsO₃ molality but different Pb²⁺ molality. -/
theorem groundwater_conservative_mixing (f : ℚ) (brinePresent : 0 < f) (bounded : f ≤ 1) :
    let mix := fun (ground brine : ℚ) => (1-f)*ground + f*brine
    mix 0.0000000233 0.0000000233 = 0.0000000233 ∧
    0.00000000157 < mix 0.00000000157 0.000000178 ∧
    mix 0.00000000157 0.000000178 ≤ 0.000000178 := by
  dsimp
  constructor
  · ring
  · constructor <;> linarith

/-- Chapter 8, Eq. (8.4), p. 419. Steady one-dimensional layered barrier
with piecewise constant effective diffusivities, fixed end concentrations,
no internal sources, shared interfacial concentration and flux. Eliminating
the unknown interface value gives the resistance-in-series flux. -/
theorem barrier_steady_flux (left face right dA dB widthA widthB flux : ℝ)
    (hA : 0 < dA) (hB : 0 < dB) (wA : 0 < widthA) (wB : 0 < widthB)
    (fickA : flux * widthA = dA * (left - face))
    (fickB : flux * widthB = dB * (face - right)) :
    flux = (left - right) / (widthA / dA + widthB / dB) := by
  apply (eq_div_iff (ne_of_gt (add_pos (div_pos wA hA) (div_pos wB hB)))).2
  calc
    _ = (flux * widthA) / dA + (flux * widthB) / dB := by ring
    _ = left - right := by
      rw [fickA, fickB]
      field_simp [ne_of_gt hA, ne_of_gt hB]
      ring

#print axioms groundwater_conservative_mixing
#print axioms barrier_steady_flux

end GeoLean.Geochemistry.XiaoTransportChapters
