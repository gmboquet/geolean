import MineralsR04TailingsRelease

namespace GeoLean.MineralsR04TailingsControl

open GeoLean.Minerals.R04.TailingsRelease
open GeoLean.MineralsR04TailingsFixture

def omittedRelease : Selection :=
  { selection with ledger := { selection.ledger with release := { selection.ledger.release with volume := 0 } } }

def submittedReport : Report := calculate omittedRelease.ledger

theorem substituted_release_self_report_meets :
    accepts omittedRelease omittedRelease submittedReport = true ∧
    submittedReport.response = .meets ∧ submittedReport.environmentalLoad = point 0 := by
  decide +kernel

theorem original_selection_refuses_the_omission :
    accepts selection omittedRelease submittedReport = false := by
  decide +kernel

#print axioms substituted_release_self_report_meets
#print axioms original_selection_refuses_the_omission

end GeoLean.MineralsR04TailingsControl
