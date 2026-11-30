import GeoLean.OneStrata.R01.OriginalFusionWords
import GeoLean.Proof.OneStrataDecimal
import GeoLean.Wire.Fields

/-! Reopen the exact registered shape and stage of the OneStrata fusion trace. The
host authenticates the observation and checks SHA-256 of each original before
constructing these inputs. The kernel independently checks the layouts and words. -/
namespace GeoLean.OneStrata.R01.OriginalFusionTrace
open GeoLean.Wire
open GeoLean.OneStrata.R01.OriginalFusionWords

private abbrev Object := List (String × Value)

structure Selection where
  checkpoint : String
  config : String
  runtime : String
  registration : String
  capture : String
  exportPin : String
  observedOutput : String

structure TensorOriginal where
  pin : String
  bytes : List UInt8

structure OriginalWords where
  globalProbability : TensorOriginal
  globalFloor : TensorOriginal
  globalLog : TensorOriginal
  localLogits : TensorOriginal
  scaledLocal : TensorOriginal
  fusedLogits : TensorOriginal
  fusedLogProbability : TensorOriginal
  learnedProbabilities : TensorOriginal
  ageGrid : TensorOriginal
  scale : TensorOriginal

private def entries? : Value → Option Object
  | .object rows => some rows
  | _ => none

private def text? : Value → Option String
  | .string text => some text
  | _ => none

private def textAt (rows : Object) (key : String) : Option String :=
  Fields.field? rows key >>= text?

private def objectAt (rows : Object) (key : String) : Option Object :=
  Fields.field? rows key >>= entries?

private def expect (rows : Object) (key text : String) : Option Unit :=
  Fields.field? rows key >>= Fields.literal? text

private def getDType (rows : Object) (key : String) : Option DType := do
  match ← textAt rows key with
  | "float16" => return .float16
  | "bfloat16" => return .bfloat16
  | "float32" => return .float32
  | "float64" => return .float64
  | _ => none

private def dtypeName : DType → String
  | .float16 => "float16"
  | .bfloat16 => "bfloat16"
  | .float32 => "float32"
  | .float64 => "float64"

private def dimensions (rows : Object) (key : String) : Option (List Nat) :=
  Fields.field? rows key >>= Fields.array? (Fields.natural? 300000)

private def checkReference (rows : Object) (key pin : String) : Option Unit := do
  let row ← Fields.field? rows key >>= Fields.object? ["bytes", "sha256"]
  expect row "sha256" pin
  let count ← Fields.field? row "bytes" >>= Fields.natural? (512 * 1024 * 1024)
  guard (0 < count)

private def tensor (outputs : Object) (name : String) (dtype : DType) (shape : List Nat)
    (axes : List String) (material : TensorOriginal) : Option Unit := do
  let row ← Fields.field? outputs name >>= Fields.object? ["format", "dtype", "shape", "axes", "bytes", "sha256"]
  expect row "format" "onestrata-tensor/1"
  expect row "dtype" (dtypeName dtype)
  expect row "sha256" material.pin
  let actualShape ← dimensions row "shape"
  let actualAxes ← Fields.field? row "axes" >>= Fields.array? text?
  let count ← Fields.field? row "bytes" >>= Fields.natural? (512 * 1024 * 1024)
  guard (actualShape = shape ∧ actualAxes = axes ∧ count = shape.foldl Nat.mul 1 * dtype.byteWidth ∧
    material.bytes.length = count)

/-- Read the represented age coordinates in order and reject nonfinite or repeated bins. -/
def checkAgeGrid (dtype : DType) (bins : Nat) (bytes : List UInt8) : Option Unit := do
  let first :: rest ← words dtype bins bytes | none
  let finite (word : Nat) : Option ℚ := IEEE.decode dtype.format word >>= (·.rational)
  let initial ← finite first
  let _ ← rest.foldlM (fun (previous : ℚ) word => do
    let age ← finite word
    guard (previous < age)
    return age) initial
  return ()

structure CheckedLayout where
  globalType : DType
  outputType : DType
  positions : Nat
  bins : Nat
  allowances : Value

/-- Match all ten original tensor descriptions and check the represented floor,
scaling and addition before exposing the registered nonlinear layout. -/
def checkedLayout (selected : Selection) (registration trace : Value) (materials : OriginalWords) :
    Option CheckedLayout := do
  let spec ← Fields.object? [
    "format", "stage", "checkpoint_sha256", "config_sha256", "runtime_registration_sha256", "shape",
    "global_dtype", "local_dtype", "axis_dtype", "output_dtype", "scale", "max_bytes", "absolute_allowances"] registration
  expect spec "format" "scicert-onestrata-r01-fusion-registration/1"
  expect spec "checkpoint_sha256" selected.checkpoint
  expect spec "config_sha256" selected.config
  expect spec "runtime_registration_sha256" selected.runtime
  let stageName ← textAt spec "stage"
  let [1, positions, bins] ← dimensions spec "shape" | none
  let count := positions * bins
  guard (0 < count ∧ count ≤ 300000)
  let globalType ← getDType spec "global_dtype"
  let localType ← getDType spec "local_dtype"
  let outputType ← getDType spec "output_dtype"
  let axisType ← getDType spec "axis_dtype"
  let scaleText ← textAt spec "scale"
  let scale ← GeoLean.Proof.OneStrataDecimal.decimalText? scaleText
  let maximum ← Fields.field? spec "max_bytes" >>= Fields.natural? (512 * 1024 * 1024)
  let allowances ← Fields.field? spec "absolute_allowances"
  let manifest ← Fields.object? [
    "format", "release_id", "source_tree_sha256", "code_git_commit", "entry_point", "branch", "originals", "stages"] trace
  expect manifest "format" "onestrata-fit-inference-trace/1"
  let originals ← objectAt manifest "originals"
  checkReference originals "checkpoint" selected.checkpoint
  checkReference originals "config" selected.config
  checkReference originals "runtime_registration" selected.runtime
  checkReference originals "fusion_registration" selected.registration
  checkReference originals "forward_capture" selected.capture
  checkReference originals "fused_export" selected.exportPin
  let stages ← objectAt manifest "stages"
  let stage ← Fields.field? stages stageName >>= Fields.object? ["decision", "inputs", "outputs"]
  expect stage "decision" "observed"
  let outputs ← objectAt stage "outputs"
  let shape := [1, positions, bins]
  let axes := ["batch", "context_position", "age_bin"]
  tensor outputs "global_probabilities" globalType shape axes materials.globalProbability
  tensor outputs "global_floor" globalType shape axes materials.globalFloor
  tensor outputs "global_log" globalType shape axes materials.globalLog
  tensor outputs "local_logits" localType shape axes materials.localLogits
  tensor outputs "scaled_local" localType shape axes materials.scaledLocal
  tensor outputs "fused_logits" outputType shape axes materials.fusedLogits
  tensor outputs "fused_log_probability" outputType shape axes materials.fusedLogProbability
  tensor outputs "learned_probabilities" outputType shape axes materials.learnedProbabilities
  tensor outputs "working_age_grid_ma" axisType [bins] ["age_bin"] materials.ageGrid
  tensor outputs "fusion_scale" .float64 [] [] materials.scale
  guard (materials.learnedProbabilities.pin = selected.observedOutput)
  let checked := [materials.globalProbability, materials.globalFloor, materials.globalLog, materials.localLogits,
    materials.scaledLocal, materials.fusedLogits, materials.fusedLogProbability, materials.learnedProbabilities,
    materials.ageGrid, materials.scale]
  guard ((checked.map fun member => member.bytes.length).sum ≤ maximum)
  checkAgeGrid axisType bins materials.ageGrid.bytes
  replay ⟨globalType, localType, outputType⟩ count scale (scaleText.startsWith "-") ⟨
    materials.globalProbability.bytes, materials.globalFloor.bytes, materials.globalLog.bytes,
    materials.localLogits.bytes, materials.scaledLocal.bytes, materials.fusedLogits.bytes, materials.scale.bytes⟩
  return ⟨globalType, outputType, positions, bins, allowances⟩

def replayTrace (selected : Selection) (registration trace : Value) (materials : OriginalWords) : Option Unit := do
  let _ ← checkedLayout selected registration trace materials
  return ()

end GeoLean.OneStrata.R01.OriginalFusionTrace
