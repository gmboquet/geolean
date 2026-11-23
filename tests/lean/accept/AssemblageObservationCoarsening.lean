import GeoLean.Validation.AssemblageHistoryLikelihood

namespace GeoLean.AssemblageObservationCoarseningFixture

open GeoLean.General.AssemblageLikelihoodSource
open GeoLean.Validation.AssemblageObservation

private def paths : List TaphonomicPath := [
  ⟨1, 1, [.positive, .negative], 1 / 2, 1 / 4⟩,
  ⟨1, 1, [.negative, .negative], 1 / 4, 1 / 2⟩,
  ⟨1, 0, [.unreported, .negative], 1 / 4, 1 / 4⟩,
]

private def response : Assemblage := ⟨1, paths⟩

#guard decide (assemblageLikelihood response [.positive, .negative] (1 / 2) = 3 / 8)
#guard decide (assemblageLikelihood response [.negative, .negative] (1 / 2) = 3 / 8)
#guard decide (assemblageLikelihood response [.unreported, .negative] (1 / 2) = 1 / 4)
#guard decide (assemblageLikelihood response [.unknown, .negative] (1 / 2) = 1)
#guard decide (assemblageLikelihood response [.unknown, .unknown] (1 / 2) = 1)
#guard decide (assemblageLikelihood response [.unknown, .unreported] (1 / 2) = 0)
#guard decide (assemblageLikelihood response [.unknown] (1 / 2) = 0)
#guard decide (compatiblePaths paths [.unknown, .negative] = paths)
#guard !callsMatch [.unreported, .negative] [.negative, .negative]

private def assayOriginal : String := r#"{
  "format": "scicert-joint-fossil-assemblage-assay/1",
  "taxa": ["tax-a", "tax-b"],
  "regime": "original-deposit",
  "reference_stage": "before-transport-and-preservation",
  "opportunity": "sha256:0000000000000000000000000000000000000000000000000000000000000001",
  "methods": {
    "reference": "sha256:0000000000000000000000000000000000000000000000000000000000000002",
    "taphonomy": "sha256:0000000000000000000000000000000000000000000000000000000000000003",
    "classification": "sha256:0000000000000000000000000000000000000000000000000000000000000004"
  },
  "endmembers": ["low", "high"],
  "assemblages": [
    {"true_taxa": [], "paths": [
      {"preserved": [], "recovered": [],
        "calls": {"tax-a": "negative", "tax-b": "negative"}, "weights": ["1/1", "1/1"]}
    ]},
    {"true_taxa": ["tax-a", "tax-b"], "paths": [
      {"preserved": ["tax-a"], "recovered": ["tax-a"],
        "calls": {"tax-a": "positive", "tax-b": "negative"}, "weights": ["1/2", "1/4"]},
      {"preserved": ["tax-a"], "recovered": ["tax-a"],
        "calls": {"tax-a": "negative", "tax-b": "negative"}, "weights": ["1/4", "1/2"]},
      {"preserved": ["tax-a"], "recovered": [],
        "calls": {"tax-a": "unreported", "tax-b": "negative"}, "weights": ["1/4", "1/4"]}
    ]}
  ]
}"#

private def originalResponse (text : String) : Option Assay :=
  decodeBytes decodeAssay text.toUTF8.data.toList {bytes := 65536}

private def selectedResponse (text : String) : Option Assemblage := do
  let decoded ← originalResponse text
  decoded.assemblages.find? (fun response => response.truth == 3)

private def originalLikelihood (observed : List Call) (fraction : ℚ) : Option ℚ :=
  (selectedResponse assayOriginal).map (fun response => assemblageLikelihood response observed fraction)

#guard originalLikelihood [.unknown, .unknown] 0 == some 1
#guard originalLikelihood [.unknown, .unknown] (3 / 4) == some 1
#guard originalLikelihood [.unknown, .unknown] 1 == some 1
#guard originalLikelihood [.positive, .negative] (3 / 4) == some (5 / 16)
#guard originalLikelihood [.unreported, .negative] (3 / 4) == some (1 / 4)
#guard (originalResponse (assayOriginal.replace "\"1/2\", \"1/4\"" "\"3/4\", \"1/4\"")).isNone
#guard (originalResponse (assayOriginal.replace "\"recovered\": [\"tax-a\"]" "\"recovered\": [\"tax-b\"]")).isNone
#guard (originalResponse (assayOriginal.replace "\"1/2\", \"1/4\"" "\"-1/2\", \"1/4\"")).isNone

private def packetOriginal (firstCall secondCall : String) : String :=
  (r#"{"format": "scicert-joint-assemblage-likelihood/0.1", "assay": "# ++ assayOriginal ++ r#",
    "history_source": "sha256:0000000000000000000000000000000000000000000000000000000000000005",
    "observation": {
      "source": "sha256:0000000000000000000000000000000000000000000000000000000000000006",
      "genealogy": "sha256:0000000000000000000000000000000000000000000000000000000000000007",
      "sample": "held-specimen", "family": "held-deposit", "event": "sampled-contact",
      "calls": {"tax-a": "observed-a", "tax-b": "observed-b"}
    },
    "histories": [
      {"id": "target", "prior": "1/2", "distribution": [
        {"true_taxa": ["tax-a", "tax-b"], "probability": "3/4"},
        {"true_taxa": [], "probability": "1/4"}
      ]},
      {"id": "alternative", "prior": "1/2", "distribution": [
        {"true_taxa": ["tax-a", "tax-b"], "probability": "1/4"},
        {"true_taxa": [], "probability": "3/4"}
      ]}
    ],
    "shared_fraction": "3/4",
    "calibration": {
      "plan": "sha256:0000000000000000000000000000000000000000000000000000000000000008",
      "register": "sha256:0000000000000000000000000000000000000000000000000000000000000009",
      "mixture_interval": ["1/2", "7/8"],
      "reference_families": ["training-deposit"]
    }
  }"#).replace "observed-a" firstCall |>.replace "observed-b" secondCall

private def replayOriginal (packet : String) : Option ReplayResult :=
  decodeBytes decodeReplay packet.toUTF8.data.toList {bytes := 65536}

private def projected (firstCall : String) : Option (ℚ × List (String × ℚ × ℚ)) :=
  (replayOriginal (packetOriginal firstCall "negative")).map fun result =>
    (result.conditioningMass, result.histories.map fun history => (history.id, history.likelihood, history.posterior))

#guard projected "positive" == some (5 / 32, [("target", 15 / 64, 3 / 4), ("alternative", 5 / 64, 1 / 4)])
#guard projected "unknown" == some (1, [("target", 1, 1 / 2), ("alternative", 1, 1 / 2)])
#guard projected "unreported" == some (1 / 8, [("target", 3 / 16, 3 / 4), ("alternative", 1 / 16, 1 / 4)])
#guard projected "negative" == some (23 / 32, [("target", 37 / 64, 37 / 92), ("alternative", 55 / 64, 55 / 92)])
#guard (replayOriginal (packetOriginal "unknown" "positive")).isNone
#guard (replayOriginal ((packetOriginal "positive" "negative").replace "\"prior\": \"1/2\"" "\"prior\": \"1/3\"")).isNone
#guard (replayOriginal ((packetOriginal "positive" "negative").replace
  "\"probability\": \"3/4\"" "\"probability\": \"1/2\"")).isNone
#guard (replayOriginal ((packetOriginal "positive" "negative").replace
  "\"shared_fraction\": \"3/4\"" "\"shared_fraction\": \"1/1\"")).isNone

#print axioms callsMatch_exact
#print axioms observed_unreported
#print axioms observed_negative
#print axioms observed_unknown
#print axioms compatiblePaths_exact
#print axioms assemblageLikelihood_compatible_sum
#print axioms probability_bounds
#print axioms decodePath_admitted
#print axioms decodeAssemblage_admitted
#print axioms decodeAssay_admitted
#print axioms AdmittedPath.probability_bounds
#print axioms AdmittedAssemblage.probability_total
#print axioms AdmittedAssemblage.likelihood_bounds
#print axioms decodeAtom_admitted
#print axioms decodeHistory_admitted
#print axioms decodeValidPacket_admitted
#print axioms AdmittedAtom.exact_response
#print axioms AdmittedHistory.likelihood_bounds
#print axioms AdmittedPacket.normalized_replay
#print axioms decodeReplay_normalized

end GeoLean.AssemblageObservationCoarseningFixture
