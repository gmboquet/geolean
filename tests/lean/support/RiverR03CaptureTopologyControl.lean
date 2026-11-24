import RiverR03CaptureTopology

namespace GeoLean.RiverR03CaptureControl

open GeoLean.RiverFormation.R03.CaptureTopology GeoLean.RiverR03CaptureFixture

def frozenAfter : Selection :=
  { selection with after :=
      { selection.after with network :=
          { selection.after.network with arrows := selection.before.network.arrows } } }

theorem frozen_arrows_keep_the_later_survey_metadata :
    frozenAfter.after.survey = selection.after.survey ∧
    frozenAfter.after.networkOriginal = selection.after.networkOriginal ∧
    frozenAfter.after.atTime = selection.after.atTime ∧
    frozenAfter.after.network.vertices = selection.after.network.vertices ∧
    frozenAfter.after.network.follows selection.oldOutlet selection.inlet witness.beforeOldPath := by
  decide +kernel

theorem frozen_topology_cannot_pass_as_an_outlet_switch :
    accepts selection frozenAfter witness = false ∧ accepts frozenAfter frozenAfter witness = false := by
  decide +kernel

#print axioms frozen_arrows_keep_the_later_survey_metadata
#print axioms frozen_topology_cannot_pass_as_an_outlet_switch

end GeoLean.RiverR03CaptureControl
