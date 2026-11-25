import GeoLean.Validation.CalibrationPredictionSource

namespace GeoLean.Validation.CalibrationPredictionSource

open GeoLean.Statistics.DependentRiskSource (Interpretation)
open MeasureTheory

/-- A report that meets the registered requirements proves the requested
  coverage on the same eligible execution and physical error target. -/
theorem Certificate.conditional_requested_coverage {originals pins approved study limits bits}
    {Ω : Type*} [MeasurableSpace Ω] (checked : Certificate originals pins approved study limits bits)
    (interpretation : Interpretation (Ω := Ω) checked.empirical.risk.selected)
    (empirical : CalibratedPredictionRisk.EmpiricalApplication interpretation approved.empirical.roles approved.budget)
    (physical : Ω → DiscrepancyApplication.Application)
    (exactCorrection : ∀ sample,
      empirical.physicalCorrection sample = (physical sample).discrepancy approved.physical.target)
    (warrants : ∀ sample channel original, originals.physical.approved.bundle.atChannel channel = some original →
      (physical sample).Confirms channel original)
    (within : checked.report.val.result.status = .withinRequirements) :
    (approved.minimumCoverage : ℝ) ≤ interpretation.law.real
      (empirical.eligible ∩ {sample | |empirical.targetError sample| ≤ (approved.maximumError : ℝ)}) := by
  letI := interpretation.probability
  have requirements := checked.report_requirements within
  have exactRadius : checked.report.val.result.upper = approved.budget.total := by
    rw [checked.exact_report]
    rfl
  have radius : (approved.budget.total : ℝ) ≤ (approved.maximumError : ℝ) := by
    rw [← exactRadius]
    exact_mod_cast requirements.1
  let run := checked.application interpretation empirical physical exactCorrection warrants
  have included : run.success ⊆
      empirical.eligible ∩ {sample | |empirical.targetError sample| ≤ (approved.maximumError : ℝ)} := by
    intro sample success
    exact ⟨success.1, success.2.trans radius⟩
  calc
    _ ≤ (checked.report.val.result.coverage : ℝ) := by exact_mod_cast requirements.2
    _ ≤ interpretation.law.real run.success :=
      checked.conditional_coverage interpretation empirical physical exactCorrection warrants
    _ ≤ _ := measureReal_mono included

#print axioms Certificate.conditional_requested_coverage

end GeoLean.Validation.CalibrationPredictionSource
