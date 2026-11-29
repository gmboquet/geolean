import GeoLean.Statistics.MovingBoxFiniteLaw
import GeoLean.Language.V1.Parser

namespace GeoLean.DF04FiniteLawAccept
open GeoLean.Statistics.MovingBoxFiniteLaw

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

private def fixtureBytes (source : String) : Bytes := GeoLean.Language.V1.Parser.utf8Bytes source

-- The fixtures retain exact bytes from the source repository and a controlled publication wrapper.
-- This finite lookup models a host that has already checked every original SHA-256.
private def originals : List (String × Bytes) := [
  ("sha256:6455fd848c71a196953fe33e1b8dbad20871b207a27f3959e1f2dd17806e8c92", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/study.sci")),
  ("sha256:2dc72c53f71c1aabb88eb4780cc1cdf405720a94c4703fd535776874c93b4cd2", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/ensemble-request.json")),
  ("sha256:013802914d2364988669ce6b88ee5d895e7fe6b8b500d58ac35ca61d6cf93b26", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/ensemble-report.json")),
  ("sha256:29c6d1174d740996018941c77aa792f806517d8903d3213927a77a872689bac6", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/sampling-request.json")),
  ("sha256:ac50604e5268d92969caa8950f5928f2d07248430de05069edae551bcd4b9ff7", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/control-workflow.json")),
  ("sha256:4fafeeb906b2f2a26f898be8228d881905f0c8c63b677e6a8374e4226f5910b1", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/base-history.sci")),
  ("sha256:e13114c5006189b5db08a92294383646f3d6333a0fe8c620f644bdf5f94fe041", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/base-history-request.json")),
  ("sha256:6e372191952ce1c7391058e0d985c813eb3c0fbc53f959051f88628d027e136f", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/base-history-report.json")),
  ("sha256:b6cacc122b26a91653a3b815cdff57108e533e7313be32afd6e41dce9ee7f85e", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/base-schedule-request.json")),
  ("sha256:9f73ba3fe5fefafcb9cda6d353b794bf67c3bd5c8406eda2d46d1988227f5ab5", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/base-stock-model.json")),
  ("sha256:5a9fa1d77d388c4250245c4f0829f63b34fb6e310dd617c0245375a887f74b33", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/base-donor-grid.json")),
  ("sha256:b5dcd664f115205e481051414c7b4f35bc793b4a2a13774e44d2e9dc3e47d3f2", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/receiver-grid.json")),
  ("sha256:0ba90e785feb063ded4368060bbf062e91eb1590f1b5c038981b3833b05fcbfc", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/changed-history.sci")),
  ("sha256:4bfbfb7a5ab8656e638b0052155e9652797224317bb62e1f82a1f92522e21c99", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/changed-history-request.json")),
  ("sha256:6e09b8a0832777ac93a338a343e92f7e7b05a3502efa63a95bc900c06366da7e", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/changed-history-report.json")),
  ("sha256:9299a0bb6409b184592b494cba8784059106678baa8b54e86edc8f9abcb415b6", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/changed-schedule-request.json")),
  ("sha256:93327c70c21654b439635fbb9cbd8b8f9f4449c7bcca39663284eaf762c61e5d", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/changed-stock-model.json")),
  ("sha256:f1682926026c55f3e0a3117e5dbc1368b27d1d69e32ca6977962425d8cb5bbd9", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/changed-donor-grid.json")),
  ("sha256:205149ae9f1e04b2fad2bd7ec83e00303e8e8d6e71fbaf71dabc8be985d0682c", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/control-ensemble-manifest.json")),
  ("sha256:6ca5c5bd889b5cbef82c7e93bbfa5619bc5f65d2687aef204cd50f6ca85850f8", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/control-proof-request.json")),
  ("sha256:6572c0606970cace125bfe71e4caf9638259d906400dc1c9db08758c75842ea5", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/control-proof-manifest.json")),
  ("sha256:514233f74b861a2d0bb2d912992986f636c98135a723ec59e9bb720fc4bbe225", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/omitted-mass-proof-request.json")),
  ("sha256:5484fdb3aca73655a053ce87da555d970f9e675488f425046ba7c2319fbc4165", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/omitted-mass-proof-manifest.json")),
  ("sha256:0b7d1a84631b0ae0257b6b2692e93a962a0401f59ba2518f3b3440b30fab52fe", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/foreign-model-proof-request.json")),
  ("sha256:14f7c763e36092e2cab558a6d60cdbc5f17ebfded7919efa77dd0ad8f17592af", fixtureBytes (include_str "../../fixtures/df04_moving_box_finite_law/foreign-model-proof-manifest.json"))
]

private def retainedDigest (bytes : Bytes) : String :=
  ((originals.find? fun entry => entry.2 == bytes).map Prod.fst).getD ""

private def resolve (pin : String) : Option Bytes := originals.lookup pin

private def checked (publication request : String) := check ({} : GeoLean.Wire.Limits) 256 retainedDigest resolve publication request

private def positive := checked "sha256:6572c0606970cace125bfe71e4caf9638259d906400dc1c9db08758c75842ea5"
  "sha256:6ca5c5bd889b5cbef82c7e93bbfa5619bc5f65d2687aef204cd50f6ca85850f8"

theorem nominal_two_case_enclosure :
    positive.map (fun selected => selected.study.enclosure) = some (2 / 3, 1) := by decide +kernel

theorem omitted_uncertain_mass_refused :
    (checked "sha256:5484fdb3aca73655a053ce87da555d970f9e675488f425046ba7c2319fbc4165"
      "sha256:514233f74b861a2d0bb2d912992986f636c98135a723ec59e9bb720fc4bbe225").isNone = true := by decide +kernel

theorem borrowed_model_refused :
    (checked "sha256:14f7c763e36092e2cab558a6d60cdbc5f17ebfded7919efa77dd0ad8f17592af"
      "sha256:0b7d1a84631b0ae0257b6b2692e93a962a0401f59ba2518f3b3440b30fab52fe").isNone = true := by decide +kernel

theorem open_history_retains_entire_upper_mass :
    (Readout.mk (1 / 3) 20 21 false).lowerMass 1 = 0 ∧
      (Readout.mk (1 / 3) 20 21 false).upperMass 1 = 1 / 3 := by decide +kernel

#print axioms nominal_two_case_enclosure
#print axioms omitted_uncertain_mass_refused
#print axioms borrowed_model_refused
#print axioms open_history_retains_entire_upper_mass
end GeoLean.DF04FiniteLawAccept
