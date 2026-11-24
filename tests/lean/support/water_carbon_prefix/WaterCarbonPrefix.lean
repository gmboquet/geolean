import GeoLean.Coupling.WaterCarbonPrefix

namespace GeoLean.WaterCarbonPrefixFixture

open GeoLean.Coupling.WaterCarbonPrefix
open GeoLean.FEM.ConservativeCellTransfer
open scoped BigOperators

-- Version geolean-water-carbon-prefix-fixture/1, projected from finite-v1.json.
def support : Support where
  transferRequest := ⟨"sha256:eeb5e9e09f5a9c9bd8650e990db184bae1bc24e50ce4a440824920b0c4987c10", 66⟩
  donorField := ⟨"sha256:9deae689bb06095c164727e4960b2d693b21a147098dd3d3c80bcda7fd1e1805", 137⟩
  donorMesh := ⟨"sha256:297426f888ae368f5e1070e28415e4b9c8abe7811f0d59ca8e1fbc636b42a48b", 47⟩
  receiverMesh := ⟨"sha256:ccc330f6969b561ec822ec680fffdf103f8cfcaca621338b66014ad502e409fb", 53⟩
  overlapAreas := ⟨"sha256:31a78bc02b7f20c0569024163cdf9371a73ce404c6e1d956149c367fcb33d132", 61⟩
  commonClock := ⟨"sha256:acaf52054fe8aac8f6659ca3fbc4a082be8f9d3c6ea2b095a99eadb89e893d44", 38⟩
  receiverDeclaration := ⟨"sha256:97e4a208890cfb1b194730ede51bc95b58784eb681985cf5967f2c8e6bb1cf5f", 140⟩

def weights : Weights (Fin 2) (Fin 2) where
  sourceVolume := fun _ => 1
  destinationVolume := fun _ => 1
  overlap := fun receiver donor => if receiver = donor then 3 / 4 else 1 / 4

def width (time : Fin 2) : ℚ := if time.val = 0 then 2 else 1

def nominalWater (time donor : Fin 2) : ℚ :=
  if time.val = 0 then (if donor.val = 0 then 4 else (-2))
  else if donor.val = 0 then (-1) else 3

def nominalSedimentCarbon (time donor : Fin 2) : ℚ :=
  if time.val = 0 then (if donor.val = 0 then 2 else 0)
  else if donor.val = 0 then 0 else 4

def sharedWaterResponse (time donor : Fin 2) : ℚ :=
  if time.val = 0 then (if donor.val = 0 then 1 else (-1))
  else if donor.val = 0 then (-2) else 2

def reference (_ : Fin 2) : ℚ := 1

def radius (time : Fin 2) : ℚ :=
  if time.val = 0 then 3 else 2

def receiverPrefix (field : Fin 2 → Fin 2 → ℚ) (receiver : Fin 2) (cut : Fin 3) : ℚ :=
  prefixIntegral width cut (fun time => weights.remap (field time) receiver)

def donorPrefix (field : Fin 2 → Fin 2 → ℚ) (cut : Fin 3) : ℚ :=
  prefixIntegral width cut (fun time => ∑ donor, weights.sourceVolume donor * field time donor)

def receiverTotal (field : Fin 2 → Fin 2 → ℚ) (cut : Fin 3) : ℚ :=
  ∑ receiver, weights.destinationVolume receiver * receiverPrefix field receiver cut

set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

theorem original_support_accepted : (check support support weights width).isSome = true := by
  decide +kernel

theorem signed_nominal_prefixes :
    List.ofFn (receiverTotal nominalWater) = [0, 4, 6] ∧
    List.ofFn (donorPrefix nominalWater) = [0, 4, 6] ∧
    List.ofFn (receiverTotal nominalSedimentCarbon) = [0, 4, 8] ∧
    List.ofFn (donorPrefix nominalSedimentCarbon) = [0, 4, 8] ∧
    List.ofFn (receiverPrefix nominalWater 0) = [0, 5, 5] ∧
    List.ofFn (receiverPrefix nominalWater 1) = [0, -1, 1] := by
  decide +kernel

theorem shared_response_and_local_radius :
    List.ofFn (receiverPrefix sharedWaterResponse 0) = [0, 1, 0] ∧
    List.ofFn (receiverPrefix (fun time donor =>
      nominalWater time donor - 2 * sharedWaterResponse time donor) 0) = [0, 3, 5] ∧
    List.ofFn (prefixIntegral width · reference) = [0, 2, 3] ∧
    List.ofFn (prefixIntegral width · radius) = [0, 6, 8] ∧
    (∀ time donor, |nominalWater time donor - reference time| ≤ radius time) := by
  decide +kernel

#print axioms original_support_accepted
#print axioms signed_nominal_prefixes
#print axioms shared_response_and_local_radius

end GeoLean.WaterCarbonPrefixFixture
