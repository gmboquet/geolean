import GeoLean.RiverFormation.R03.CaptureTopology

namespace GeoLean.RiverR03CaptureFixture

open GeoLean.General GeoLean.RiverFormation.R03.CaptureTopology

private def source (name : String) : SourceIndex := ⟨"fixture:" ++ name, name.utf8ByteSize⟩

private def support : MappedSupport :=
  ⟨"mapped reach", source "common chart", source "common footprint", source "common clock"⟩

private def vertices : List String := ["inlet", "fork", "old-arm", "new-arm", "old-outlet", "new-outlet"]

private def common : List Arrow :=
  [⟨"inlet", "fork"⟩, ⟨"old-arm", "old-outlet"⟩, ⟨"new-arm", "new-outlet"⟩]

def selection : Selection where
  version := "geolean-river-r03-capture-topology/1"
  request := source "registered switch"
  support := support
  inlet := "inlet"
  oldOutlet := "old-outlet"
  newOutlet := "new-outlet"
  before := ⟨source "earlier survey", source "earlier network", support, 17 / 2,
    ⟨vertices, ⟨"fork", "old-arm"⟩ :: common⟩⟩
  after := ⟨source "later survey", source "later network", support, 19 / 2,
    ⟨vertices, ⟨"fork", "new-arm"⟩ :: common⟩⟩

def witness : SwitchWitness :=
  ⟨["fork", "old-arm", "old-outlet"], ["inlet", "fork", "old-arm", "old-outlet"],
    ["fork", "new-arm", "new-outlet"], ["inlet", "fork", "new-arm", "new-outlet"]⟩

theorem recorded_paths_and_closed_cuts_are_admitted : accepts selection selection witness = true := by
  decide +kernel

theorem observed_outlets_switch_on_the_adopted_bracket :
    selection.before.atTime = 17 / 2 ∧ selection.after.atTime = 19 / 2 ∧
    selection.before.network.Reaches "inlet" "old-outlet" ∧
    (¬ selection.before.network.Reaches "inlet" "new-outlet") ∧
    selection.after.network.Reaches "inlet" "new-outlet" ∧
    (¬ selection.after.network.Reaches "inlet" "old-outlet") :=
  ⟨rfl, rfl, (checked_outlet_switch recorded_paths_and_closed_cuts_are_admitted).2.2⟩

#print axioms recorded_paths_and_closed_cuts_are_admitted
#print axioms observed_outlets_switch_on_the_adopted_bracket

end GeoLean.RiverR03CaptureFixture
