import GeoLean.Dynamics.RegisteredFEMReplay
import GeoLean.Wire.GrammarAscii

/-! Original forcing and sampling registrations from the pinned study inputs
at SciCert commit 70bedd863f9854d7c922280b2efc7a35a4ca5fca. -/
namespace RegisteredFEMFixtures
open GeoLean.Wire GeoLean.Wire.Fields GeoLean.Dynamics.FEMForcingTransfer

private def forcingRegistration : String :=
  "{\n  \"affine_source_sha256\": \"sha256:1459bb96a6546de45a54bdc374c48e93da12658eb1a35205f2bddf9783a5a1f3\",\n  \"cell_loads\": [\"1/1\", \"2/1\"],\n  \"format\": \"scicert-e2e-upstream-fem-forcing/1\",\n  \"output_tolerance\": \"1/10\",\n  \"transfer\": {\n    \"component\": \"slow\",\n    \"gain\": \"1/2500\",\n    \"kind\": \"static-affine-qoi-to-additive-derivative/v1\",\n    \"offset\": \"1/1\"\n  }\n}\n"

private def samplingRegistration : String :=
  "{\n  \"affine_source_sha256\": \"sha256:1459bb96a6546de45a54bdc374c48e93da12658eb1a35205f2bddf9783a5a1f3\",\n  \"cell_loads\": [\"1/1\", \"2/1\"],\n  \"format\": \"scicert-e2e-upstream-fem-forcing/2\",\n  \"output_tolerance\": \"1/10\",\n  \"reservoir_sampling\": {\n    \"kind\": \"scaled-centered-fem-forcing-to-reservoir/v1\",\n    \"scale\": \"1/10\"\n  },\n  \"transfer\": {\n    \"component\": \"slow\",\n    \"gain\": \"1/2500\",\n    \"kind\": \"static-affine-qoi-to-additive-derivative/v1\",\n    \"offset\": \"1/1\"\n  }\n}\n"

private def zeroGainRegistration : String :=
  "{\n  \"affine_source_sha256\": \"sha256:1459bb96a6546de45a54bdc374c48e93da12658eb1a35205f2bddf9783a5a1f3\",\n  \"cell_loads\": [\"1/1\", \"2/1\"],\n  \"format\": \"scicert-e2e-upstream-fem-forcing/2\",\n  \"output_tolerance\": \"1/10\",\n  \"reservoir_sampling\": {\n    \"kind\": \"scaled-centered-fem-forcing-to-reservoir/v1\",\n    \"scale\": \"1/10\"\n  },\n  \"transfer\": {\n    \"component\": \"slow\",\n    \"gain\": \"0/1\",\n    \"kind\": \"static-affine-qoi-to-additive-derivative/v1\",\n    \"offset\": \"1/1\"\n  }\n}\n"

private def originalBytes (text : String) : List UInt8 := Canonical.toBytes text.toList

private def affineDigest := "sha256:1459bb96a6546de45a54bdc374c48e93da12658eb1a35205f2bddf9783a5a1f3"
private def forcing : Registration := ⟨affineDigest, [1, 2], true, 1, 1/2500, 1/10, 0⟩
private def sampling : Registration := { forcing with samplingScale := 1/10 }

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem original_forcing_registration :
    decodeBytes (decodeRegistration 4096) (originalBytes forcingRegistration) {} = some forcing :=
  by decide +kernel

theorem original_sampling_registration :
    decodeBytes (decodeRegistration 4096) (originalBytes samplingRegistration) {} = some sampling :=
  by decide +kernel

theorem zero_gain_rejected :
    decodeBytes (decodeRegistration 4096)
      (originalBytes zeroGainRegistration) {} = none :=
  by decide +kernel

#print axioms original_forcing_registration
#print axioms original_sampling_registration
#print axioms zero_gain_rejected
end RegisteredFEMFixtures
