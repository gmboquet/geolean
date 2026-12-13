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

namespace GeoLean.Hydrogeology.SoluteTransport

/-- Chapter 7, Table 7.2 and p. 369. Conservative solvent transfers
on an arbitrary finite transport graph, possibly with boundary feeders.
Each row must exhaust the new solvent mass. The result bounds dissolved
Ba on every downstream support through the given time horizon. Inputs
include boundary nodes, which may copy their previous concentrations. -/
theorem barium_transport_ceiling {I : Type*} [Fintype I]
    (mass c : ℕ → I → ℝ) (water : ℕ → I → I → ℝ) (steps : ℕ)
    (init : ∀ j, c 0 j ≤ 0.0001995)
    (pos : ∀ t < steps, ∀ j, 0 < mass (t+1) j)
    (inflow : ∀ t < steps, ∀ j i, 0 ≤ water t j i)
    (solvent : ∀ t < steps, ∀ j, ∑ i, water t j i = mass (t+1) j)
    (solute : ∀ t < steps, ∀ j, mass (t+1) j * c (t+1) j =
      ∑ i, water t j i * c t i) :
    ∀ t ≤ steps, ∀ j, c t j ≤ 0.0001995 ∧ 0.0009505 ≤ 0.00115 - c t j := by
  intro t
  induction t with
  | zero =>
    intro _ j
    exact ⟨init j, by linarith [init j]⟩
  | succ t ih =>
    intro ht j
    have bound : c (t+1) j ≤ 0.0001995 := by
      apply le_of_mul_le_mul_left _ (pos t ht j)
      rw [solute t ht j]
      calc
        _ ≤ ∑ i, water t j i * 0.0001995 := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (ih (by omega) i).1 (inflow t ht j i)
        _ = _ := by rw [← Finset.sum_mul, solvent t ht j]
    exact ⟨bound, by linarith⟩

/-- Chapter 8, Eq. (8.4). Constant cross-section with no sources, any
finite number of layers. Each local Fick relation may have a residual in
concentration units, after multiplying flux by layer resistance. This
bounds the global flux error including imperfect interface closure. -/
theorem layered_barrier_flux_bound (n : ℕ) (c resistance : ℕ → ℝ) (flux : ℝ)
    (R : 0 < ∑ i ∈ Finset.range n, resistance i) :
    |flux - (c 0 - c n) / (∑ i ∈ Finset.range n, resistance i)| ≤
      (∑ i ∈ Finset.range n, |flux * resistance i - (c i - c (i+1))|) /
        (∑ i ∈ Finset.range n, resistance i) := by
  have telescope : ∑ i ∈ Finset.range n, (c i - c (i+1)) = c 0 - c n := by
    simpa using Finset.sum_range_sub' c n
  have h := Finset.abs_sum_le_sum_abs (fun i => flux * resistance i - (c i - c (i+1)))
    (Finset.range n)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, telescope] at h
  apply (le_div_iff₀ R).mpr
  rw [← abs_of_pos R, ← abs_mul, abs_of_pos R, sub_mul, div_mul_cancel₀ _ R.ne']
  exact h

/-- Mont Terri through-diffusion, Van Loon et al. (2003). On identical
nonzero gradient magnitudes, with effective diffusivities in 10⁻¹² m²/s
and half a last digit added to the published ranges, the HTO surrogate
overpredicts the independent chloride and iodide flux magnitudes. -/
theorem opalinus_tracer_flux (g H Cl I : ℝ) (gradient : 0 < g)
    (hto : 11.5 ≤ H) (chloride : Cl ≤ 5.55) (iodide : I ≤ 4.65) :
    2.07 * (Cl * g) < H * g ∧ 2.47 * (I * g) < H * g := by
  rw [← mul_assoc, ← mul_assoc]
  exact ⟨mul_lt_mul_of_pos_right (by linarith) gradient,
         mul_lt_mul_of_pos_right (by linarith) gradient⟩

#print axioms barium_transport_ceiling
#print axioms layered_barrier_flux_bound
#print axioms opalinus_tracer_flux

end GeoLean.Hydrogeology.SoluteTransport

namespace GeoLean.Hydrogeology.SoluteTransport

alias linear_sorption_retards_transport :=
  GeoLean.Geochemistry.XiaoTransportChecks.linear_sorption_retards_transport
alias two_cell_diffusion_step :=
  GeoLean.Geochemistry.XiaoTransportChecks.two_cell_diffusion_step

alias groundwater_conservative_mixing :=
  GeoLean.Geochemistry.XiaoTransportChapters.groundwater_conservative_mixing
alias barrier_steady_flux :=
  GeoLean.Geochemistry.XiaoTransportChapters.barrier_steady_flux

end GeoLean.Hydrogeology.SoluteTransport
