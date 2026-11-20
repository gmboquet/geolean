import GeoLean.General.ScientificTypeSource
import GeoLean.General.PhysicalChart

/-! Original-byte decoding for bounded affine physical-chart declarations. -/
namespace GeoLean.General.PhysicalChartSource

open GeoLean.Wire GeoLean.Wire.Fields GeoLean.General.ScientificTypeSource
open GeoLean.General.PhysicalChart

def vector2? (bits : Nat) (value : Value) : Option Vector2 := do
  let entries ← vector? bits 2 value
  match entries with
  | [x, y] => some ⟨x, y⟩
  | _ => none

def matrix2? (bits : Nat) (value : Value) : Option Matrix2 := do
  let rows ← matrix? bits 2 value
  match rows with
  | [[a, b], [c, d]] => some ⟨a, b, c, d⟩
  | _ => none

/-- Decode the complete fixed-2D declaration.  Singular maps, negative source
volume, asymmetric diffusion and all shape/field mismatches fail closed. -/
def physicalChart? (bits : Nat) (value : Value) : Option GeoLean.General.PhysicalChart.Declaration := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "physical-chart" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["domain", "physical_frame", "measure_source", "gradient_source",
    "operator_source", "source_volume", "map", "source_gradient", "source_diffusion"]
    (← field? fields "payload")
  let domain ← identifierString? (← field? payload "domain")
  let physicalFrame ← identifierString? (← field? payload "physical_frame")
  let measureSource ← identifierString? (← field? payload "measure_source")
  let gradientSource ← identifierString? (← field? payload "gradient_source")
  let operatorSource ← identifierString? (← field? payload "operator_source")
  let sourceVolume ← rational? bits (← field? payload "source_volume")
  let map ← object? ["matrix", "translation"] (← field? payload "map")
  let matrix ← matrix2? bits (← field? map "matrix")
  let translation ← vector2? bits (← field? map "translation")
  let sourceGradient ← vector2? bits (← field? payload "source_gradient")
  let sourceDiffusion ← matrix2? bits (← field? payload "source_diffusion")
  if nonzero : matrix.det ≠ 0 then
    if nonnegative : 0 ≤ sourceVolume then
      if symmetric : sourceDiffusion.transpose = sourceDiffusion then
        some ⟨identifier, domain, physicalFrame, measureSource, gradientSource, operatorSource,
          sourceVolume, matrix, translation, sourceGradient, sourceDiffusion,
          nonzero, nonnegative, symmetric⟩
      else none
    else none
  else none

structure OriginalPhysicalChartCertificate (bytes requestBytes : List UInt8) (limits : Limits)
    (bits : Nat) (sourceDigest : String) (chart : GeoLean.General.PhysicalChart.Declaration) (request : ChartRequest) where
  decoded : decodeBytes (physicalChart? bits) bytes limits = some chart
  request_decoded : decodeBytes (request? sourceDigest) requestBytes limits = some request

theorem OriginalPhysicalChartCertificate.source_meaning {bytes requestBytes limits bits sourceDigest chart request}
    (certificate : OriginalPhysicalChartCertificate bytes requestBytes limits bits sourceDigest chart request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      physicalChart? bits value = some chart) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

def vector3? (bits : Nat) (value : Value) : Option Vector3 := do
  let entries ← vector? bits 3 value
  match entries with
  | [x, y, z] => some ⟨x, y, z⟩
  | _ => none

def matrix3? (bits : Nat) (value : Value) : Option Matrix3 := do
  let rows ← matrix? bits 3 value
  match rows with
  | [[a, b, c], [d, e, f], [g, h, i]] => some ⟨a, b, c, d, e, f, g, h, i⟩
  | _ => none

/-- Decode the complete fixed-3D declaration.  The source/request envelope and
source-indexed fields are shared with the 2D decoder; only the fixed-arity
rational geometry changes. -/
def physicalChart3? (bits : Nat) (value : Value) : Option GeoLean.General.PhysicalChart.Declaration3 := do
  let fields ← object? ["format", "id", "kind", "payload"] value
  literal? "scicert-scientific-types/0.1" (← field? fields "format")
  literal? "physical-chart" (← field? fields "kind")
  let identifier ← string? (← field? fields "id")
  if !identifierSyntax identifier then none
  let payload ← object? ["domain", "physical_frame", "measure_source", "gradient_source",
    "operator_source", "source_volume", "map", "source_gradient", "source_diffusion"]
    (← field? fields "payload")
  let domain ← identifierString? (← field? payload "domain")
  let physicalFrame ← identifierString? (← field? payload "physical_frame")
  let measureSource ← identifierString? (← field? payload "measure_source")
  let gradientSource ← identifierString? (← field? payload "gradient_source")
  let operatorSource ← identifierString? (← field? payload "operator_source")
  let sourceVolume ← rational? bits (← field? payload "source_volume")
  let map ← object? ["matrix", "translation"] (← field? payload "map")
  let matrix ← matrix3? bits (← field? map "matrix")
  let translation ← vector3? bits (← field? map "translation")
  let sourceGradient ← vector3? bits (← field? payload "source_gradient")
  let sourceDiffusion ← matrix3? bits (← field? payload "source_diffusion")
  if nonzero : matrix.det ≠ 0 then
    if nonnegative : 0 ≤ sourceVolume then
      if symmetric : sourceDiffusion.transpose = sourceDiffusion then
        some ⟨identifier, domain, physicalFrame, measureSource, gradientSource, operatorSource,
          sourceVolume, matrix, translation, sourceGradient, sourceDiffusion,
          nonzero, nonnegative, symmetric⟩
      else none
    else none
  else none

structure OriginalPhysicalChart3Certificate (bytes requestBytes : List UInt8) (limits : Limits)
    (bits : Nat) (sourceDigest : String) (chart : GeoLean.General.PhysicalChart.Declaration3) (request : ChartRequest) where
  decoded : decodeBytes (physicalChart3? bits) bytes limits = some chart
  request_decoded : decodeBytes (request? sourceDigest) requestBytes limits = some request

theorem OriginalPhysicalChart3Certificate.source_meaning {bytes requestBytes limits bits sourceDigest chart request}
    (certificate : OriginalPhysicalChart3Certificate bytes requestBytes limits bits sourceDigest chart request) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      physicalChart3? bits value = some chart) ∧
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      request? sourceDigest value = some request) :=
  ⟨decodeBytes_sound certificate.decoded, decodeBytes_sound certificate.request_decoded⟩

#print axioms OriginalPhysicalChartCertificate.source_meaning
#print axioms OriginalPhysicalChart3Certificate.source_meaning

end GeoLean.General.PhysicalChartSource
