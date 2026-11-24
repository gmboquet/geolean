import HabR04ReceivingWater

namespace GeoLean.HabR04WaterControl

open GeoLean.HAB.R04.ReceivingWater GeoLean.HabR04WaterFixture

def shiftedWindow : Selection :=
  { selection with second :=
      { selection.second with window := { selection.second.window with start := 11 } } }

theorem unchanged_water_amounts_leave_the_report_identical :
    calculate shiftedWindow = independentlyExpected := by decide +kernel

theorem gapped_window_refused_despite_identical_report :
    accepts selection shiftedWindow independentlyExpected = false ∧
    accepts shiftedWindow shiftedWindow independentlyExpected = false := by
  decide +kernel

#print axioms unchanged_water_amounts_leave_the_report_identical
#print axioms gapped_window_refused_despite_identical_report

end GeoLean.HabR04WaterControl
