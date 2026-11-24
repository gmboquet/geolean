import GeoLean.Scientific.NormSource

namespace GeoLean.W38OriginalNormFixture

open GeoLean.General GeoLean.General.ScientificTypeSource MeasureTheory

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private def bytes (text : String) : List UInt8 := text.toUTF8.data.toList
private def limits : GeoLean.Wire.Limits := {bytes := 512, depth := 8, nodes := 128}

private def normBytes := bytes (include_str "../../fixtures/w38-norm-source/norm.json")
private def normRequestBytes := bytes (include_str "../../fixtures/w38-norm-source/norm-request.json")
private def carrierBytes := bytes (include_str "../../fixtures/w38-norm-source/carrier.json")
private def carrierRequestBytes := bytes (include_str "../../fixtures/w38-norm-source/carrier-request.json")

private def normSource : SourceIndex :=
  ⟨"sha256:5328f23af6f397122b73b022428fd188a3b86757d47794e04be44f1486f5e7e2", normBytes.length⟩

private def carrierSource : SourceIndex :=
  ⟨"sha256:adfd391c09e62ac066c55924c3609e7324a73759fcbe8b2be4029f867850e1af", carrierBytes.length⟩

private def normRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:c17434322ae4d5250995fbfb9d4a9bd64baae6177ad56984863ddc08da25d0bf",
    "mathematical", [], normSource.digest⟩

private def carrierRequest : ChartRequest :=
  ⟨"scientific-declaration", "sha256:e62f030b742f1d7209cc33b17dba7822d65cff11568d937042e0ba09a8490355",
    "mathematical", [], carrierSource.digest⟩

private def norm : NormDeclaration :=
  ⟨"fixture-energy", "fixture-carrier", "energy/v1", some 2, by decide, by decide⟩

private def carrier : FunctionSpaceDeclaration :=
  ⟨"fixture-carrier", "fixture-domain", "fixture-vector", "sobolev-h1/v1", by decide⟩

private def originalNorm :
    OriginalNormCertificate normBytes normRequestBytes limits 64 normSource.digest norm normRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

private def originalCarrier :
    OriginalFunctionSpaceCertificate carrierBytes carrierRequestBytes limits carrierSource.digest carrier carrierRequest :=
  ⟨by decide +kernel, by decide +kernel⟩

private def frame : CoordinateFrame := ⟨⟨"selected fixture frame", 0⟩, "root", 2⟩
private def domain : Domain := ⟨⟨"selected fixture domain", 0⟩, frame, "fixture-domain", .none⟩

private def value : VectorType :=
  ⟨⟨"selected fixture vector", 0⟩, 1, {}, frame.source.digest, domain.identifier, by decide⟩

private def space : FunctionSpace := ⟨carrierSource, domain, value, .sobolevH1, rfl⟩

private def resolveDomain (label : String) : Option Domain :=
  if label = "fixture-domain" then some domain else none

private def resolveValue (label : String) : Option VectorType :=
  if label = "fixture-vector" then some value else none

private def selection : FunctionNormSelection :=
  ⟨normSource, carrierSource, normRequest, carrierRequest, .energy, some 2⟩

private def run (selected : FunctionNormSelection) (carrierSpace : FunctionSpace) :
    Option (FunctionNorm carrierSpace) :=
  replayOriginalFunctionNorm normBytes normRequestBytes carrierBytes carrierRequestBytes limits limits 64
    selected resolveDomain resolveValue carrierSpace

theorem original_norm_and_carrier_are_accepted : (run selection space).isSome = true := by decide +kernel

theorem original_norm_retains_formula_and_weight {result : FunctionNorm space}
    (accepted : run selection space = some result) :
    result.source = normSource ∧ result.kind = .energy ∧ result.weight = some 2 ∧
      space.regularity = .sobolevH1 := by
  unfold run at accepted
  rw [replayOriginalFunctionNorm_eq_resolve originalNorm originalCarrier] at accepted
  obtain ⟨_, source, kind, weight, regularity⟩ :=
    originalNorm.resolveOriginalFunctionNorm_exact originalCarrier accepted
  exact ⟨source, kind, weight, regularity kind⟩

theorem original_norm_scales_the_selected_energy_integral {result : FunctionNorm space}
    (accepted : run selection space = some result) (measure : Measure (Fin 2 → ℝ))
    (operator : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (gradient : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    result.energySquaredValue measure operator gradient =
      some (2 * ∫ point, (quadraticDiffusionFields operator gradient).density point ∂measure) := by
  unfold run at accepted
  rw [replayOriginalFunctionNorm_eq_resolve originalNorm originalCarrier] at accepted
  simpa using originalNorm.resolveOriginalFunctionNorm_energy originalCarrier accepted
    (weight := 2) rfl rfl measure operator gradient

theorem same_norm_and_carrier_bytes_refuse_a_foreign_carrier :
    (run selection {space with source := ⟨"foreign carrier", carrierSource.bytes⟩}).isNone = true := by
  decide +kernel

theorem same_norm_and_carrier_bytes_refuse_another_weight :
    (run {selection with weight := some 3} space).isNone = true := by
  decide +kernel

private def longerValue : VectorType := {value with length := 2, length_positive := by decide}
private def changedCarrier : FunctionSpace := {space with value := longerValue, domain_exact := rfl}

theorem same_norm_and_carrier_bytes_refuse_reindexed_vector_contents :
    (run selection changedCarrier).isNone = true := by
  decide +kernel

theorem same_norm_and_carrier_bytes_refuse_another_request_target :
    (run {selection with normRequest := {normRequest with target := carrierRequest.target}} space).isNone = true := by
  decide +kernel

#print axioms original_norm_and_carrier_are_accepted
#print axioms original_norm_retains_formula_and_weight
#print axioms original_norm_scales_the_selected_energy_integral
#print axioms same_norm_and_carrier_bytes_refuse_a_foreign_carrier
#print axioms same_norm_and_carrier_bytes_refuse_another_weight
#print axioms same_norm_and_carrier_bytes_refuse_reindexed_vector_contents
#print axioms same_norm_and_carrier_bytes_refuse_another_request_target

end GeoLean.W38OriginalNormFixture
