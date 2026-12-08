import Mathlib.Data.Real.Basic

/-! A physical-time guard for numerical workflows that drive a solver at a
fixed step while their forcing is indexed by a different physical period. -/
namespace GeoLean.Dynamics.PhysicalTimeStep

/-- Relative solver time needed for a requested physical interval. -/
noncomputable def requestedRelativeSpan (physicalPeriod conversion : ℝ) : ℝ :=
  physicalPeriod / conversion

/-- Physical time advanced by a relative solver step. -/
def advancedPhysicalSpan (relativeStep conversion : ℝ) : ℝ :=
  relativeStep * conversion

theorem aligned_span_exact (physicalPeriod conversion : ℝ)
    (conversionNonzero : conversion ≠ 0) :
    advancedPhysicalSpan (requestedRelativeSpan physicalPeriod conversion) conversion =
      physicalPeriod := by
  simp [advancedPhysicalSpan, requestedRelativeSpan, div_mul_cancel₀ _ conversionNonzero]

/-- A fixed step larger than the relative period overshoots its physical target. -/
theorem oversized_step_exceeds_period {physicalPeriod conversion fixedStep : ℝ}
    (conversionPositive : 0 < conversion)
    (stepTooLarge : requestedRelativeSpan physicalPeriod conversion < fixedStep) :
    physicalPeriod < advancedPhysicalSpan fixedStep conversion := by
  simpa [advancedPhysicalSpan, requestedRelativeSpan] using
    ((div_lt_iff₀ conversionPositive).mp stepTooLarge)

theorem one_year_step_overshoots {conversion fixedStep : ℝ}
    (conversionPositive : 0 < conversion)
    (stepTooLarge : requestedRelativeSpan 1 conversion < fixedStep) :
    (1 : ℝ) < advancedPhysicalSpan fixedStep conversion :=
  oversized_step_exceeds_period conversionPositive stepTooLarge

end GeoLean.Dynamics.PhysicalTimeStep
