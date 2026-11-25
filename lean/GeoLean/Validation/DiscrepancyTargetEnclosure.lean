import GeoLean.Validation.DiscrepancyTransferSource

namespace GeoLean.Validation.DiscrepancyTransferSource

open DiscrepancyApplication (Application)

/-- A separate enclosure of the selected candidate value combines with the
  conditional discrepancy bound on the same target. -/
theorem Certificate.conditional_physical_target_interval {originals pins approved limits bits}
    (checked : Certificate originals pins approved limits bits) (application : Application)
    (premises : ∀ channel original, approved.bundle.atChannel channel = some original →
      application.Confirms channel original) {lower upper : ℝ}
    (candidateInterval : application.candidate approved.target ∈ Set.Icc lower upper) :
    application.physical approved.target ∈ Set.Icc
      (lower - (checked.report.val.result.upper : ℝ))
      (upper + (checked.report.val.result.upper : ℝ)) := by
  have discrepancy := abs_le.mp (checked.conditional_target_bound application premises)
  unfold Application.discrepancy at discrepancy
  exact ⟨by linarith only [candidateInterval.1, discrepancy.2],
    by linarith only [candidateInterval.2, discrepancy.1]⟩

#print axioms Certificate.conditional_physical_target_interval

end GeoLean.Validation.DiscrepancyTransferSource
