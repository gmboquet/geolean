import Mathlib.Tactic

/-!
# OpenSWPC generalized-Zener memory relaxation: a Crank--Nicolson control

Maeda et al. (2017), physical PDF page 3 equation (6), gives each memory
variable a linear relaxation term `-r/τσ` plus a strain-rate drive. Physical
page 4 says the constitutive and memory equations use a first-order
Crank--Nicolson time step. This module isolates one scalar memory component
with a fixed drive during one step. Positive relaxation time and time step
are explicit. The unforced step is contractive even when the corresponding
explicit Euler step would be unstable.

This is a conditional one-component numerical V&V result. It does not prove
the coupled 3D staggered-grid solver, the material closure, attenuation fit,
boundary conditions, or any published seismogram.
-/

namespace GeoLean.Dynamics.OpenSWPCMemoryCN

noncomputable def step (duration relaxationTime drive before : ℝ) : ℝ :=
  ((2 * relaxationTime - duration) * before -
    2 * relaxationTime * duration * drive) /
    (2 * relaxationTime + duration)

noncomputable def factor (duration relaxationTime : ℝ) : ℝ :=
  (2 * relaxationTime - duration) / (2 * relaxationTime + duration)

theorem step_satisfies_cn_residual
    (duration relaxationTime drive before : ℝ)
    (durationPositive : 0 < duration)
    (relaxationPositive : 0 < relaxationTime) :
    (step duration relaxationTime drive before - before) / duration =
      -(step duration relaxationTime drive before + before) /
        (2 * relaxationTime) - drive := by
  have durationNonzero : duration ≠ 0 := ne_of_gt durationPositive
  have relaxationNonzero : relaxationTime ≠ 0 := ne_of_gt relaxationPositive
  have denominatorNonzero : 2 * relaxationTime + duration ≠ 0 := by
    positivity
  unfold step
  field_simp [durationNonzero, relaxationNonzero, denominatorNonzero]
  ring

theorem unforced_step_eq_factor
    (duration relaxationTime before : ℝ) :
    step duration relaxationTime 0 before =
      factor duration relaxationTime * before := by
  unfold step factor
  ring

theorem factor_abs_le_one
    (duration relaxationTime : ℝ)
    (durationNonnegative : 0 ≤ duration)
    (relaxationPositive : 0 < relaxationTime) :
    |factor duration relaxationTime| ≤ 1 := by
  have denominatorPositive : 0 < 2 * relaxationTime + duration := by
    positivity
  have numeratorBound :
      |2 * relaxationTime - duration| ≤ 2 * relaxationTime + duration := by
    apply abs_le.mpr
    constructor <;> linarith
  unfold factor
  rw [abs_div, abs_of_pos denominatorPositive]
  exact (div_le_one denominatorPositive).2 numeratorBound

theorem unforced_abs_nonincrease
    (duration relaxationTime before : ℝ)
    (durationNonnegative : 0 ≤ duration)
    (relaxationPositive : 0 < relaxationTime) :
    |step duration relaxationTime 0 before| ≤ |before| := by
  rw [unforced_step_eq_factor, abs_mul]
  calc
    |factor duration relaxationTime| * |before| ≤ 1 * |before| :=
      mul_le_mul_of_nonneg_right
        (factor_abs_le_one duration relaxationTime durationNonnegative
          relaxationPositive) (abs_nonneg before)
    _ = |before| := one_mul _

theorem zero_memory_stays_zero
    (duration relaxationTime : ℝ) :
    step duration relaxationTime 0 0 = 0 := by
  simp [step]

#print axioms step_satisfies_cn_residual
#print axioms unforced_step_eq_factor
#print axioms factor_abs_le_one
#print axioms unforced_abs_nonincrease
#print axioms zero_memory_stays_zero

end GeoLean.Dynamics.OpenSWPCMemoryCN
