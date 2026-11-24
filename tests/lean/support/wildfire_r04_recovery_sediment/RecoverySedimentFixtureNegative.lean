import RecoverySedimentFixture

namespace GeoLean.RecoverySedimentFixture

open GeoLean.Wildfire.R04.RecoverySediment

def alteredRows : List Window :=
  original.rows.modify 1 (fun row => { row with opening := 9 })

-- One stock input has changed. The submitted report is recomputed from that input.
def altered : Selection :=
  { original with
    origins := { original.origins with
      stocks := ⟨"sha256:e54c22002f937630e686f412a9fdb564d4889c8f02eda77a09c854cfadaabce0", 229⟩
      report := ⟨"sha256:48c331d9782098ce89c7c503368fc7c2f4d425b4bed1ec6b59dedbac64c19f3a", 670⟩
    }
    rows := alteredRows
    report := summarize alteredRows original.tolerance
  }

theorem stock_gap_refused : (check original altered).isNone = true := by
  decide +kernel

theorem recomputed_report_retains_fluxes_and_terminal_stocks :
    altered.rows.map Window.input = original.rows.map Window.input ∧
      altered.rows.map Window.outlet = original.rows.map Window.outlet ∧
      altered.rows.map Window.stabilized = original.rows.map Window.stabilized ∧
      altered.origins.initialStock = original.origins.initialStock ∧
      altered.origins.finalStock = original.origins.finalStock ∧
      altered.report = summarize altered.rows altered.tolerance ∧
      altered.report.horizonResidual = 1 := by
  decide +kernel

theorem stock_gap_refused_under_reselection :
    follows altered.origins.start altered.origins.initialStock altered.origins.finish
      altered.origins.finalStock altered.rows = false ∧
    (check altered altered).isNone = true := by
  decide +kernel

#print axioms stock_gap_refused
#print axioms recomputed_report_retains_fluxes_and_terminal_stocks
#print axioms stock_gap_refused_under_reselection

end GeoLean.RecoverySedimentFixture
