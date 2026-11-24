import GeoLean.Minerals.R02.ExcavationContact

namespace GeoLean.ExcavationContactFixture

open GeoLean.Minerals.R02.ExcavationContact

-- Exact projections of the synthetic original roles in stages-v1.json.
def original : Selection where
  origins := {
    chart := ⟨"sha256:423fffc16581cf2d11f6070ed4cfe17c8a16e268ab21cc221a9d65eafe3e1b1f", 120⟩
    stageRoster := ⟨"sha256:d614d4b3fd3621e5664fda17690bb5293d4036a5aee608c82837fb09ed16347b", 196⟩
    law := ⟨"sha256:e11b36cdd5b999e6fc02964de11260a3895c3b6b91e93213b1934bb8ccdbc443", 240⟩
    loadHistory := ⟨"sha256:237ab1114e15bb5d0a5ad1020e0a029a455fe35f34d3e761db3f3a893e3935e8", 491⟩
    porePressure := ⟨"sha256:51c0487a70cc23485f9a69b31ef31f1a7ae3a71e9d8b7d97dfc464cb4c70e958", 243⟩
    assessment := ⟨"sha256:2b7e8f901c34aa56257c14fc7309929a7e9da8c4ebe362350c2f2e25254ebeed", 572⟩
    patch := "synthetic-contact"
    start := 0
    finish := 3
  }
  stages :=
    [ { id := "first-cut", start := 0, finish := 1, area := 2, normalForce := 100, drivingForce := 50, friction := 1 / 2, cohesion := 10, support := 5, porePressure := ⟨3, 5⟩ }
    , { id := "supported-cut", start := 1, finish := 2, area := 2, normalForce := 100, drivingForce := 50, friction := 1 / 2, cohesion := 10, support := 5, porePressure := ⟨14, 17⟩ }
    , { id := "final-cut", start := 2, finish := 3, area := 2, normalForce := 100, drivingForce := 50, friction := 1 / 2, cohesion := 10, support := 5, porePressure := ⟨18, 22⟩ } ]
  assessments :=
    [ ⟨"first-cut", ⟨10, 12⟩, .positiveMargin⟩
    , ⟨"supported-cut", ⟨-2, 1⟩, .unresolved⟩
    , ⟨"final-cut", ⟨-7, -3⟩, .negativeMargin⟩ ]

theorem exact_stages_admitted : (check original original).isSome = true := by
  decide +kernel

theorem exact_three_stage_margins :
    original.assessments =
      [⟨"first-cut", ⟨10, 12⟩, .positiveMargin⟩,
        ⟨"supported-cut", ⟨-2, 1⟩, .unresolved⟩,
        ⟨"final-cut", ⟨-7, -3⟩, .negativeMargin⟩] := by
  decide +kernel

theorem positive_lower_sum_retains_negative_stage :
    (original.assessments.map fun row => row.margin.lower).sum = 1 ∧
      (original.assessments[2]?).map Assessment.verdict = some .negativeMargin := by
  decide +kernel

#print axioms exact_stages_admitted
#print axioms exact_three_stage_margins
#print axioms positive_lower_sum_retains_negative_stage

end GeoLean.ExcavationContactFixture
