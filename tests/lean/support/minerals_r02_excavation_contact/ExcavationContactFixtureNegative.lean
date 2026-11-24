import ExcavationContactFixture

namespace GeoLean.ExcavationContactFixture

open GeoLean.Minerals.R02.ExcavationContact

-- The new pin binds the exact single-verdict substitution.
def altered : Selection :=
  { original with
    origins := { original.origins with assessment := ⟨"sha256:daccaf507aec81631826a9c720c17fdf2507aa504a78bc239397877f04615c87", 572⟩ }
    assessments := original.assessments.modify 2 (fun row => { row with verdict := .positiveMargin })
  }

theorem substituted_verdict_refused : (check original altered).isNone = true := by
  decide +kernel

theorem unchanged_original_stage_and_negative_band :
    altered.stages = original.stages ∧
    altered.assessments.map (fun row => (row.stageId, row.margin)) =
      original.assessments.map (fun row => (row.stageId, row.margin)) ∧
    (altered.assessments[2]?).map Assessment.margin = some ⟨-7, -3⟩ ∧
    (altered.assessments[2]?).map Assessment.verdict = some .positiveMargin := by
  decide +kernel

theorem substituted_verdict_refused_under_reselection :
    (check altered altered).isNone = true := by
  decide +kernel

#print axioms substituted_verdict_refused
#print axioms unchanged_original_stage_and_negative_band
#print axioms substituted_verdict_refused_under_reselection

end GeoLean.ExcavationContactFixture
