import GeoLean.Minerals.R04.TailingsRelease

namespace GeoLean.MineralsR04TailingsFixture

open GeoLean.General
open GeoLean.Coupling.ReactionConstitutiveBalance (Band)
open GeoLean.Minerals.R04.TailingsRelease

private def role (name : String) : SourceIndex :=
  ⟨"fixture:" ++ name, name.utf8ByteSize⟩

def selection : Selection where
  version := "geolean-minerals-r04-tailings-release/1"
  support :=
    { request := role "request", protocol := role "protocol", model := role "model"
      stocks := role "stocks", reaction := role "reaction", directedTransfer := role "directed-water"
      receivingObservation := role "receiving-observation", environmentalRelease := role "external-release"
      responseLimit := role "released-load-criterion", constituent := "fixture constituent"
      tailingsBoundary := "tailings", groundwaterBoundary := "groundwater"
      startSeconds := 0, finishSeconds := 120 }
  ledger :=
    { externalSolidIn := 0, externalTailingsWaterIn := 0, externalGroundwaterIn := 2
      solidChange := -5, tailingsWaterChange := 2, groundwaterChange := 1
      convertedToMobile := 5, transfer := ⟨4, ⟨1 / 2, 1⟩⟩
      release := ⟨4, ⟨1, 5 / 4⟩⟩, loadLimit := 3 }

def independentlyExpected : Report := ⟨0, ⟨-1, 1⟩, ⟨-2, 1⟩, ⟨-1, 0⟩, ⟨4, 5⟩, .exceeds⟩

theorem exact_report_preserves_release_exceedance :
    accepts selection selection independentlyExpected = true := by decide +kernel

theorem nominal_balance_closes_at_the_same_adverse_release :
    selection.ledger.solidResidual = 0 ∧ selection.ledger.tailingsResidual 3 = 0 ∧
    selection.ledger.groundwaterResidual 3 4 = 0 ∧
    selection.ledger.externalResidual 4 = 0 ∧ independentlyExpected.response = .exceeds := by
  decide +kernel

theorem every_admitted_released_load_exceeds {routed released : ℚ}
    (routeWithin : selection.ledger.transfer.concentration.Contains routed)
    (releaseWithin : selection.ledger.release.concentration.Contains released) :
    selection.ledger.loadLimit < selection.ledger.release.volume * released := by
  exact (checked_accounting exact_report_preserves_release_exceedance routeWithin releaseWithin).2.2.2.2.2.2

#print axioms exact_report_preserves_release_exceedance
#print axioms nominal_balance_closes_at_the_same_adverse_release
#print axioms every_admitted_released_load_exceeds

end GeoLean.MineralsR04TailingsFixture
