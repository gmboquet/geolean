import GeoLean.Wildfire.R04.RecoverySediment

namespace GeoLean.RecoverySedimentFixture

open GeoLean.Wildfire.R04.RecoverySediment

-- Synthetic stock and flux projections from the separately pinned original roles.
def original : Selection where
  origins := {
    chart := ⟨"sha256:2a3b252e3ec9060661de06736dc970c859b19bbd5ee99412d4864169f048b115", 112⟩
    roster := ⟨"sha256:2d0fe3a0c685f41b236685129ecb0e55a30650602e6d9c8534039a7d53ec9bd1", 276⟩
    stocks := ⟨"sha256:58cc3aaab83235afa009932e594db6573e0788828324dce4d1612d86d2be3227", 229⟩
    fluxes := ⟨"sha256:bad44968adc8bf82417fc18a2bd2e3f4921543158bccfbd4422e7c9b8896d7ab", 294⟩
    report := ⟨"sha256:1dda6fcfb8f28b22e88e10bdfa4cf7d9acb732e6db49c0a120690d3de1e65167", 669⟩
    catchment := "synthetic-catchment"
    fraction := "synthetic-sediment-fraction"
    start := 0
    finish := 3
    initialStock := 5
    finalStock := 3
  }
  rows := [
    { start := 0, finish := 1, opening := 5, closing := 8, incoming := 2, mobilized := 9, outlet := 4, stabilized := 4 },
    { start := 1, finish := 2, opening := 8, closing := 4, incoming := 1, mobilized := 4, outlet := 6, stabilized := 2 },
    { start := 2, finish := 3, opening := 4, closing := 3, incoming := 0, mobilized := 1, outlet := 2, stabilized := 1 }
  ]
  tolerance := 1 / 2
  report := {
    windows := [
      { start := 0, finish := 1, outlet := 4, residual := 0, withinTolerance := true },
      { start := 1, finish := 2, outlet := 6, residual := 1, withinTolerance := false },
      { start := 2, finish := 3, outlet := 2, residual := -1, withinTolerance := false }
    ]
    totalOutlet := 12
    horizonResidual := 0
    horizonWithinTolerance := true
    allWindowsWithinTolerance := false
  }

theorem exact_linked_rows_admitted : (check original original).isSome = true := by
  decide +kernel

theorem exact_window_and_horizon_balances :
    original.report.windows.map WindowReport.residual = [0, 1, -1] ∧
      original.report.windows.map WindowReport.withinTolerance = [true, false, false] ∧
      original.report.horizonResidual = 0 ∧ original.report.horizonWithinTolerance = true ∧
      original.report.allWindowsWithinTolerance = false := by
  decide +kernel

theorem exact_terminal_stock_change_and_outlet :
    (original.rows.map Window.storageChange).sum = -2 ∧
      (original.rows.map Window.outlet).sum = 12 := by
  decide +kernel

#print axioms exact_linked_rows_admitted
#print axioms exact_window_and_horizon_balances
#print axioms exact_terminal_stock_change_and_outlet

end GeoLean.RecoverySedimentFixture
