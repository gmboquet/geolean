import GeoLean.Flooding.R04.BlockSeverity

namespace GeoLean.BlockSeverityFixture

open GeoLean.Flooding.R04.BlockSeverity

-- Version geolean-flooding-r04-block-severity-fixture/1, projected from cohort-v1.json.
def extremeA : Member where
  name := "extremeA"
  clock := ⟨"sha256:badb8d5d9d44fabd2b24fb1c4686f50fce31d47f03c3205878516994f3cfd2a6", 77⟩
  depthProtocol := ⟨"sha256:a54a24b9a182482b2b339eba9246b65e810fcba880054a58db167a402fcc253c", 82⟩
  hydrographProtocol := ⟨"sha256:f11058efa47c128ea78697acebccda9ec0e1e69bd86f0712bad6169253eb50f5", 84⟩
  stratum := .extremeCandidate
  wetThreshold := 1
  extremeThreshold := 10
  depthSlots := 2
  dischargeSlots := 2
  candidate := {
    original := ⟨"sha256:d55dab7a30b279d09113204157066175254760a9ddea9268f630588ad37aac49", 90⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨10, 11⟩, none]
  }
  reference := {
    original := ⟨"sha256:4aa5ab35da4ae31391bdc7f361f8bbf697ed57651ae73e41a90ef19bf61b7ae2", 90⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨10, 11⟩, none]
  }
  observed := {
    original := ⟨"sha256:d4a57ceaebc1782c3dd527e6be3f6f4a45b2b91c43a62f40886377c50209b15b", 89⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨10, 11⟩, none]
  }

def extremeB : Member where
  name := "extremeB"
  clock := ⟨"sha256:d5ceb40863fedcb1d386bd8ece1ee4201ea695fe7653195bfa9f2295300ca22e", 77⟩
  depthProtocol := ⟨"sha256:32c7641ecef3d2fbc7d62c820050626ed285b82c0b4a990ae9ec0e7b45c6fac8", 82⟩
  hydrographProtocol := ⟨"sha256:35ab31ed80d918ebfcb06198b18255b3213d0bf8311a7a8577abd061cd01894e", 84⟩
  stratum := .extremeCandidate
  wetThreshold := 1
  extremeThreshold := 10
  depthSlots := 2
  dischargeSlots := 2
  candidate := {
    original := ⟨"sha256:67facfabfea7d1f5e67bf9258f683073f17f7d2e552a61ae2cf243d2c7c02460", 90⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨9, 11⟩, some ⟨8, 9⟩]
  }
  reference := {
    original := ⟨"sha256:ddde3e30aca70b9eeb3194fd2b72a691d4127149e13716e6fadd0f15961c0e97", 90⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨10, 11⟩, none]
  }
  observed := {
    original := ⟨"sha256:893586ca63668d86618c73dfaaeb8c2469f01abbe0554555683ce3a8f43e09cd", 89⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨10, 11⟩, none]
  }

def controlA : Member where
  name := "controlA"
  clock := ⟨"sha256:932de646ce86b02f9c098084248803afc1a1c228cb06ede4e383a95ccaeea1ce", 77⟩
  depthProtocol := ⟨"sha256:15a470aa7b0d003e49e8bc5596d0f205a539b7bca9c7d98ac060ce78e754ec85", 82⟩
  hydrographProtocol := ⟨"sha256:0ca4e5200eadd7db3f41a7e2ad888f138c787266cb6eaac260f29794d1f55c4c", 84⟩
  stratum := .noFloodControl
  wetThreshold := 1
  extremeThreshold := 10
  depthSlots := 2
  dischargeSlots := 2
  candidate := {
    original := ⟨"sha256:8f14837ae193063efbc21b58a6790431efacb3992bed7ca9a0ceb39ad087ae2a", 93⟩
    depths := [some ⟨0, 0⟩, some ⟨0, 1 / 2⟩]
    discharges := [none, some ⟨0, 1⟩]
  }
  reference := {
    original := ⟨"sha256:36eddb17efdfbc646c5c47297f393744ec407e8b6ac67287daa3d0399bb35c48", 93⟩
    depths := [some ⟨0, 0⟩, some ⟨0, 1 / 2⟩]
    discharges := [none, some ⟨0, 1⟩]
  }
  observed := {
    original := ⟨"sha256:686a9cfbbf06fba4b7bb4adf7366ea2615e83db527dd05859cad40dfff23d81c", 92⟩
    depths := [some ⟨0, 0⟩, some ⟨0, 1 / 2⟩]
    discharges := [none, some ⟨0, 1⟩]
  }

def extremeC : Member where
  name := "extremeC"
  clock := ⟨"sha256:80bfbf32b913a463ed8c836be7e9aba368d35d36037f5ca6c9bb51a0a108864f", 77⟩
  depthProtocol := ⟨"sha256:9ac8ab2b4140351953bdaab467387eb47563ae0944ccb74fe8297506978895dd", 82⟩
  hydrographProtocol := ⟨"sha256:69b85c3ef83aa72c1b34f6438cdc3aedc41534f49d86b06c2d411684c0b0e6d4", 84⟩
  stratum := .extremeCandidate
  wetThreshold := 1
  extremeThreshold := 10
  depthSlots := 2
  dischargeSlots := 2
  candidate := {
    original := ⟨"sha256:2264092562469b005b6d742d3183d4c20dbc30659d8de3d6c8b4ef8ac7abf22d", 90⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨10, 11⟩, none]
  }
  reference := {
    original := ⟨"sha256:93a4382d4276b6ef7229e7fa6b78188e241f35506e5cb770757ef7f7a34315c4", 90⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨10, 11⟩, none]
  }
  observed := {
    original := ⟨"sha256:de8f3a575e7d93a92c72c166bed4e637402f52b0c8656aad0feef2d0b6a3d884", 89⟩
    depths := [some ⟨1, 2⟩, none]
    discharges := [some ⟨10, 11⟩, none]
  }

def controlB : Member where
  name := "controlB"
  clock := ⟨"sha256:b95bb782da3a1cb148a4823c2c829be223b6ee992f705629b2e6b97e723fae86", 77⟩
  depthProtocol := ⟨"sha256:7d55297c63058654b5e0760e6e3f0f70f21e325b54c7fabc22ac0bec88d4ac2e", 82⟩
  hydrographProtocol := ⟨"sha256:8f755165e0b74ddef2b0aa39f99ac5de90f48fa8ce7b96f954ec54ed90281eaf", 84⟩
  stratum := .noFloodControl
  wetThreshold := 1
  extremeThreshold := 10
  depthSlots := 2
  dischargeSlots := 2
  candidate := {
    original := ⟨"sha256:6f7aee97b0536315893d519e2d633c6ddd6a2495416e0119ac97db7433993bc6", 93⟩
    depths := [some ⟨0, 0⟩, some ⟨0, 1 / 2⟩]
    discharges := [none, some ⟨0, 1⟩]
  }
  reference := {
    original := ⟨"sha256:3902a8cbfc132a11a238ab28e9d2bc077436b2b5a9f6295fe6bb83101d1a50b8", 93⟩
    depths := [some ⟨0, 0⟩, some ⟨0, 1 / 2⟩]
    discharges := [none, some ⟨0, 1⟩]
  }
  observed := {
    original := ⟨"sha256:bfc94460c93508c769615d26c77fe2e8db2c6423d4ba4819efa90f21386406ef", 92⟩
    depths := [some ⟨0, 0⟩, some ⟨0, 1 / 2⟩]
    discharges := [none, some ⟨0, 1⟩]
  }

def original : Cohort where
  registration := ⟨"sha256:865e1d026a0b03bb59a740ebb4f5d1f152b7aa5ea4d4c9140c25a19a4d9c2332", 53⟩
  analysis := ⟨"sha256:bda6ebfa7122ded732b1de1d39ffec9a8f04218a63a21886d44a823390176f43", 72⟩
  roster := ⟨"sha256:025fcffcedf4531481b9188cf528d81dbe0cb60da924c689116a47f4a2469381", 2783⟩
  publication := ⟨"sha256:abde86b4542f9369aa97fd7034738f5da43af4a03092d7518a893e57120f38f4", 297⟩
  blocks := [[extremeA, extremeB, controlA], [extremeC, controlB]]
  extremeBlockCount := 2
  noFloodBlockCount := 2

def extremeComponents (c : Cohort) : List (ℕ × Decision) :=
  c.components .extremeCandidate Member.severityDecision

def controlComponents (c : Cohort) : List (ℕ × Decision) :=
  c.components .noFloodControl Member.noFloodDecision

theorem frozen_cohort_admitted : (check original original).isSome = true := by
  decide +kernel

theorem peak_lower_and_dry_upper_rules :
    extremeA.candidate.severity 1 10 = .extreme ∧
    extremeB.candidate.severity 1 10 = .unresolved ∧
    controlA.noFloodDecision = .within := by
  decide +kernel

theorem severity_and_control_component_losses :
    extremeComponents original = [(0, .unresolved), (1, .within)] ∧
    controlComponents original = [(0, .within), (1, .within)] := by
  decide +kernel

theorem component_denominators_and_means :
    (extremeComponents original).length = 2 ∧ (controlComponents original).length = 2 ∧
    meanBounds ((extremeComponents original).map Prod.snd) = (0, 1 / 2) ∧
    meanBounds ((controlComponents original).map Prod.snd) = (0, 0) := by
  decide +kernel

#print axioms frozen_cohort_admitted
#print axioms peak_lower_and_dry_upper_rules
#print axioms severity_and_control_component_losses
#print axioms component_denominators_and_means

end GeoLean.BlockSeverityFixture
