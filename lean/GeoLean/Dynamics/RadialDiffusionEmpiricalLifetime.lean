import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Empirical radial-diffusion and lifetime closures

Shprits, Thorne, Reeves, and Friedel, *Radial diffusion modeling with
empirical lifetimes: comparison with CRRES observations*, Annales Geophysicae
23, 1467–1471 (2005), DOI `10.5194/angeo-23-1467-2005`; original PDF SHA-256
`8a94826ced88ea0d9bec14170edcc465b4d023c0854be19ec2ee12ba8bf9e767`.
The source anchors are physical page 2, Eq. (3), and physical page 3, the
unnumbered empirical lifetime `τ = (3 / Kp)` days outside the plasmapause.

This module proves only algebraic properties of those prescribed empirical
closures. It does not derive the Fokker–Planck reduction, specify a numerical
scheme, reproduce a CRRES comparison, or validate a physical lifetime. The
source's stated diffusion range is `1 ≤ Kp ≤ 6`; the lifetime statement is
restricted to that same range. The separate ten-day lifetime inside the
plasmapause is not needed by these closure properties.
-/

namespace GeoLean.Dynamics.RadialDiffusionEmpiricalLifetime

/-- Empirical magnetic-fluctuation diffusion coefficient in Eq. (3).
`Real.rpow` represents the real base-ten exponent, while the exponent ten on
`L` is an ordinary natural-number power. Units are inherited from the source
model and are not supplied by this real-valued definition. -/
noncomputable def empiricalDiffusion (kp L : ℝ) : ℝ :=
  Real.rpow 10 ((506 / 1000 : ℝ) * kp - 9325 / 1000) * L ^ 10

/-- Empirical electron lifetime outside the plasmapause, measured in days. -/
noncomputable def empiricalLifetimeDays (kp : ℝ) : ℝ := 3 / kp

/-- Eq. (3) is strictly positive at fixed positive `L`. The algebraic fact
holds for every real `kp`; empirical interpretation remains bounded to the
source's stated `1 ≤ Kp ≤ 6` range. -/
theorem empiricalDiffusion_pos {kp L : ℝ} (LPositive : 0 < L) :
    0 < empiricalDiffusion kp L := by
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (pow_pos LPositive 10)

/-- Eq. (3) vanishes at `L = 0`, outside the paper's positive `L`-shell
simulation interval. -/
theorem empiricalDiffusion_zero_at_zero (kp : ℝ) :
    empiricalDiffusion kp 0 = 0 := by
  simp [empiricalDiffusion]

/-- At fixed positive `L`, Eq. (3) strictly increases with `Kp` throughout
its stated source range. -/
theorem empiricalDiffusion_strictMonoOn_sourceRange {L : ℝ}
    (LPositive : 0 < L) :
    StrictMonoOn (fun kp : ℝ => empiricalDiffusion kp L) (Set.Icc 1 6) := by
  intro lowerKp _lowerInRange upperKp _upperInRange kpOrder
  unfold empiricalDiffusion
  apply mul_lt_mul_of_pos_right _ (pow_pos LPositive 10)
  apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
  nlinarith

/-- The prescribed lifetime is positive for positive `Kp`. -/
theorem empiricalLifetimeDays_pos {kp : ℝ} (kpPositive : 0 < kp) :
    0 < empiricalLifetimeDays kp := by
  exact div_pos (by norm_num) kpPositive

/-- At `Kp = 1`, the empirical lifetime is exactly three days. -/
theorem empiricalLifetimeDays_at_one : empiricalLifetimeDays 1 = 3 := by
  norm_num [empiricalLifetimeDays]

/-- At `Kp = 6`, the empirical lifetime is exactly one-half day. -/
theorem empiricalLifetimeDays_at_six : empiricalLifetimeDays 6 = 1 / 2 := by
  norm_num [empiricalLifetimeDays]

/-- The empirical lifetime is at most three days on the source range. -/
theorem empiricalLifetimeDays_le_three {kp : ℝ} (kpLower : 1 ≤ kp) :
    empiricalLifetimeDays kp ≤ 3 := by
  have kpPositive : 0 < kp := by linarith
  apply (div_le_iff₀ kpPositive).2
  nlinarith

/-- The empirical lifetime is at least one-half day on the source range. -/
theorem half_le_empiricalLifetimeDays {kp : ℝ}
    (kpLower : 1 ≤ kp) (kpUpper : kp ≤ 6) :
    1 / 2 ≤ empiricalLifetimeDays kp := by
  have kpPositive : 0 < kp := by linarith
  apply (le_div_iff₀ kpPositive).2
  nlinarith

/-- Equivalent bundled form: `1 ≤ Kp ≤ 6` gives `1/2 ≤ τ ≤ 3` days. -/
theorem empiricalLifetimeDays_mem_Icc {kp : ℝ}
    (kpLower : 1 ≤ kp) (kpUpper : kp ≤ 6) :
    empiricalLifetimeDays kp ∈ Set.Icc (1 / 2) 3 := by
  exact ⟨half_le_empiricalLifetimeDays kpLower kpUpper,
    empiricalLifetimeDays_le_three kpLower⟩

/-- The closure gives a lifetime strictly below one day when `Kp > 3`.
This theorem does not identify every storm with a particular `Kp` value. -/
theorem empiricalLifetimeDays_lt_one {kp : ℝ} (kpAboveThree : 3 < kp) :
    empiricalLifetimeDays kp < 1 := by
  have kpPositive : 0 < kp := by linarith
  apply (div_lt_iff₀ kpPositive).2
  nlinarith

/-- The empirical lifetime strictly decreases with `Kp` on the source range. -/
theorem empiricalLifetimeDays_strictAntiOn_sourceRange :
    StrictAntiOn empiricalLifetimeDays (Set.Icc 1 6) := by
  intro lowerKp lowerInRange upperKp _upperInRange kpOrder
  have lowerPositive : 0 < lowerKp := by
    have lowerAtLeastOne : (1 : ℝ) ≤ lowerKp := lowerInRange.1
    linarith
  have upperPositive : 0 < upperKp := by linarith
  change 3 / upperKp < 3 / lowerKp
  apply (div_lt_div_iff₀ upperPositive lowerPositive).2
  nlinarith

#print axioms empiricalDiffusion
#print axioms empiricalLifetimeDays
#print axioms empiricalDiffusion_pos
#print axioms empiricalDiffusion_zero_at_zero
#print axioms empiricalDiffusion_strictMonoOn_sourceRange
#print axioms empiricalLifetimeDays_pos
#print axioms empiricalLifetimeDays_at_one
#print axioms empiricalLifetimeDays_at_six
#print axioms empiricalLifetimeDays_le_three
#print axioms half_le_empiricalLifetimeDays
#print axioms empiricalLifetimeDays_mem_Icc
#print axioms empiricalLifetimeDays_lt_one
#print axioms empiricalLifetimeDays_strictAntiOn_sourceRange

end GeoLean.Dynamics.RadialDiffusionEmpiricalLifetime
