import GeoLean.RiverFormation.R04.ReliefPublication

open GeoLean.RiverFormation.R04
open GeoLean.RiverFormation.R04.ReliefPublication

private def original (pin text : String) : Original := ⟨pin, text.toUTF8.data.toList⟩

private def relief : ReliefOriginals.Documents := {
  request := original "sha256:2d86e5f4ce7adf4281ebf195439d31fe3fd1158db8a391f3eb325c464235d1f4"
    (include_str "../../fixtures/river_formation_r04_publication/signed-request.json")
  clock := original "sha256:73a19ef1bde7ceca9fd4d358c8851c0317ce411245df909b5c6b04839bcd24c5"
    (include_str "../../fixtures/river_formation_r04_relief/clock.json")
  history := original "sha256:11070fa3eacb491a987993cb999f55c2a547d07e0d6d64f5ecee63f052983691"
    (include_str "../../fixtures/river_formation_r04_publication/signed-history.json")
  candidate := original "sha256:0e6fcc9cfbb38ad1f1e5830434f60194dbe0a136d3ad349593102451a3b17c53"
    (include_str "../../fixtures/river_formation_r04_publication/signed-candidate.json")
  report := original "sha256:c62f5b6448ce2de0a10ddfcee78da5ff106b556ecddbb7b8a80b997c5f550e26"
    (include_str "../../fixtures/river_formation_r04_publication/signed-report.json")
}

private def selected : Documents := {
  manifest := original "sha256:7b0b435a2f3bccc674d4ce49b633bb985176cc981e7f3bdf71b4da84d30b3f49"
    (include_str "../../fixtures/river_formation_r04_publication/publication.json")
  selection := original "sha256:ee6f7b2373bbcb48b90685fc6ff450f36e191487eb2cb57ef4411cecf6169528"
    (include_str "../../fixtures/river_formation_r04_publication/publication-selection.json")
  proofRequest := original "sha256:622c5908cd2a5f616810bea16c8f867a7b4017d189773d7ab59b6402e500b921"
    (include_str "../../fixtures/river_formation_r04_publication/registered-proof-request.json")
  projectionSource := original "sha256:96c7ff3536718aa9b67fbdf379c7fcd05468b13caff6a7c09d21231859a80792"
    (include_str "../../fixtures/river_formation_r04_publication/projection-source.py")
  relief := relief
}

private def wrongCount : Documents := { selected with
  manifest := original "sha256:83695229e3eb7dfc81718e8a0d620c6f2dc15e6f51573417622ec49a2232f024"
    (include_str "../../fixtures/river_formation_r04_publication/wrong-count-publication.json") }

private def overstated : Documents := { selected with
  manifest := original "sha256:ac9091de145e10474a4d571eb9ea5ac3763b85ab75d38d3a50d1d173aba756ba"
    (include_str "../../fixtures/river_formation_r04_publication/overstated-publication.json") }

private def withheldAlias : Documents := { selected with
  manifest := original "sha256:ea0c97e5c51f48820b2e2712315efe01578b472dd2bb5389f29181734dca6a8c"
    (include_str "../../fixtures/river_formation_r04_publication/colliding-publication.json")
  selection := original "sha256:0fd00aa7a5da87d820b2e3c84f25970e0fc0aa55648671cfea363ae54cf4979b"
    (include_str "../../fixtures/river_formation_r04_publication/colliding-selection.json") }

private def wrongProjection : Documents := { selected with
  manifest := original "sha256:72f503c78d54210d39b69eb7cc583c089b7618aa8a2ad3357ff6e7863d45464a"
    (include_str "../../fixtures/river_formation_r04_publication/substituted-projection-publication.json")
  projectionSource := ⟨"sha256:28b4aa049c5d4e0eea2b9a7dae385193ad7fe5e8c4c3d90341e8b5bac093ca8e",
    selected.projectionSource.bytes ++ [10]⟩ }

private def approved (documents : Documents) : Approval where
  manifest := documents.manifest.measuredDigest
  selection := documents.selection.measuredDigest
  proofRequest := selected.proofRequest.measuredDigest
  candidate := ⟨"sha256:b8472884b68989889c86c899466fffbe89ad514ef0f6d857ba87d76083ff7376",
    "sha256:335d05e1a4e12bd821f70b016b8069b0b0fa16cc8aef058baa8c3bcbde6a01eb",
    "sha256:d80c75563dc80a930b2d892a78e795811b95f01efb7676235cfce0336e5e9b02"⟩
  trustSnapshot := "sha256:13d383234f9b5ed08bd965313fa89ed281e05cc9a4f3639ae70712028a113540"

private inductive Observation where
  | accepted (accuracy : ReliefOriginals.Accuracy)
  | rejected (reason : Failure)
  deriving DecidableEq

private def observe (approval : Approval) (documents : Documents) : Observation :=
  match check approval documents {} with
  | .ok checked => .accepted checked.relief.report.accuracy
  | .error reason => .rejected reason

private def requireObservation (name : String) (expected actual : Observation) : IO Unit := do
  unless actual = expected do
    throw (IO.userError ("River R04 publication control failed: " ++ name))
  IO.println ("River R04 publication control passed: " ++ name)

#eval do
  requireObservation "open disposition" (.accepted .openBound) (observe (approved selected) selected)
  requireObservation "independent manifest approval" (.rejected .admission)
    (observe (approved selected) wrongCount)
  requireObservation "repinned wrong byte count" (.rejected .manifest)
    (observe (approved wrongCount) wrongCount)
  requireObservation "overstated accuracy" (.rejected .inconsistentAccuracy)
    (observe (approved overstated) overstated)
  requireObservation "withheld original alias" (.rejected .selection)
    (observe (approved withheldAlias) withheldAlias)
  requireObservation "substituted projection" (.rejected .formalRequest)
    (observe (approved wrongProjection) wrongProjection)
  requireObservation "withdrawn original" (.rejected .admission)
    (observe { approved selected with unavailable := [selected.relief.history.measuredDigest] } selected)

#print axioms Checked.manifestByteMeaning
#print axioms Checked.formalRequestByteMeaning
#print axioms ReliefOriginals.Checked.encloses
