import GeoLean.Numerics.IntegerSubcycling

/-!
# MOM6-COBALT-NWA12 v1.0 barotropic timestep

Ross et al. (2023), Section 2.1 and Table 1, physical PDF pages 5–6.
Time is in seconds. One 600 s baroclinic interval contains an integer
number of equal barotropic steps. The cap is 90% of the contemporaneous
maximum stable step. Thermodynamics and biogeochemistry update at 1800 s.
-/

namespace GeoLean.Dynamics.MOM6COBALTNWA12Subcycling

open GeoLean.Numerics.IntegerSubcycling

/-- An exact construction of the source's largest permitted barotropic
step during a single baroclinic interval. The physical stability limit
is an input to the selector. -/
theorem barotropic_step_is_largest
    {maximumStableStep : ℝ} (hstable : 0 < maximumStableStep) :
    let limit := (9 / 10 : ℝ) * maximumStableStep
    let count := substepCount 600 limit
    0 < count ∧ 600 / (count : ℝ) < limit ∧
      (count : ℝ) * (600 / (count : ℝ)) = 600 ∧
      ∀ candidate : ℕ, 0 < candidate → 600 / (candidate : ℝ) < limit →
        600 / (candidate : ℝ) ≤ 600 / (count : ℝ) :=
  largest_substep (by norm_num) (mul_pos (by norm_num) hstable)

#print axioms barotropic_step_is_largest

end GeoLean.Dynamics.MOM6COBALTNWA12Subcycling
