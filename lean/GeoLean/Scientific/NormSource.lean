import GeoLean.General.ScientificTypeSource
import GeoLean.General.SourceCorrespondence

/-! A typed function norm must belong to the selected original norm and
function-space declarations. Source authentication and field membership are
separate premises. -/
namespace GeoLean.General.ScientificTypeSource

open GeoLean.Wire MeasureTheory

private def regularityName : Regularity → String
  | .measurable => "measurable/v1"
  | .continuous => "continuous/v1"
  | .sobolevH1 => "sobolev-h1/v1"
  | .hDiv => "h-div/v1"

private def normFormulaName : NormKind → String
  | .euclidean => "euclidean/v1"
  | .weightedEuclidean => "weighted-euclidean/v1"
  | .energy => "energy/v1"
  | .l2Squared => "l2-squared/v1"

structure FunctionNormSelection where
  normSource : SourceIndex
  carrierSource : SourceIndex
  normRequest : ChartRequest
  carrierRequest : ChartRequest
  formula : NormKind
  weight : Option ℚ

def FunctionNormSelection.Matches (selected : FunctionNormSelection)
    (normDigest : String) (normBytes : Nat) (carrierDigest : String) (carrierBytes : Nat)
    (norm : NormDeclaration) (carrier : FunctionSpaceDeclaration)
    (normRequest carrierRequest : ChartRequest)
    (resolveDomain : String → Option Domain) (resolveValue : String → Option VectorType)
    (space : FunctionSpace) : Prop :=
  selected.normSource = ⟨normDigest, normBytes⟩ ∧
    selected.carrierSource = ⟨carrierDigest, carrierBytes⟩ ∧
    selected.carrierSource = space.source ∧
    normRequest = selected.normRequest ∧ carrierRequest = selected.carrierRequest ∧
    normRequest.rootKind = "scientific-declaration" ∧ carrierRequest.rootKind = "scientific-declaration" ∧
    norm.space = carrier.identifier ∧
    resolveDomain carrier.domain = some space.domain ∧
    resolveValue carrier.valueType = some space.value ∧
    carrier.regularity = regularityName space.regularity ∧
    FunctionSpace.check space.source space.domain space.value space.regularity = some space ∧
    norm.kind = normFormulaName selected.formula ∧ norm.weight = selected.weight

private instance (selected : FunctionNormSelection)
    (normDigest : String) (normBytes : Nat) (carrierDigest : String) (carrierBytes : Nat)
    (norm : NormDeclaration) (carrier : FunctionSpaceDeclaration)
    (normRequest carrierRequest : ChartRequest)
    (resolveDomain : String → Option Domain) (resolveValue : String → Option VectorType) (space : FunctionSpace) :
    Decidable (selected.Matches normDigest normBytes carrierDigest carrierBytes norm carrier
      normRequest carrierRequest resolveDomain resolveValue space) := by
  unfold FunctionNormSelection.Matches
  infer_instance

private def checkFunctionNorm (selected : FunctionNormSelection)
    (normDigest : String) (normBytes : Nat) (carrierDigest : String) (carrierBytes : Nat)
    (norm : NormDeclaration) (carrier : FunctionSpaceDeclaration) (normRequest carrierRequest : ChartRequest)
    (resolveDomain : String → Option Domain) (resolveValue : String → Option VectorType)
    (space : FunctionSpace) : Option (FunctionNorm space) :=
  if selected.Matches normDigest normBytes carrierDigest carrierBytes norm carrier
      normRequest carrierRequest resolveDomain resolveValue space then
    FunctionNorm.check selected.normSource space selected.formula selected.weight
  else none

/-- Resolve the original norm over the same checked carrier and approved
domain and value declarations. The selected formula and weight must match
the bytes before the existing typed norm checker is called. -/
def OriginalNormCertificate.resolveOriginalFunctionNorm
    {normBytes normRequestBytes normLimits width normDigest norm normRequest}
    (_original : OriginalNormCertificate normBytes normRequestBytes normLimits width normDigest norm normRequest)
    {carrierBytes carrierRequestBytes carrierLimits carrierDigest carrier carrierRequest}
    (_originalCarrier : OriginalFunctionSpaceCertificate carrierBytes carrierRequestBytes carrierLimits
      carrierDigest carrier carrierRequest)
    (selected : FunctionNormSelection) (resolveDomain : String → Option Domain)
    (resolveValue : String → Option VectorType)
    (space : FunctionSpace) : Option (FunctionNorm space) :=
  checkFunctionNorm selected normDigest normBytes.length carrierDigest carrierBytes.length
    norm carrier normRequest carrierRequest resolveDomain resolveValue space

theorem OriginalNormCertificate.resolveOriginalFunctionNorm_exact
    {normBytes normRequestBytes normLimits width normDigest norm normRequest}
    (original : OriginalNormCertificate normBytes normRequestBytes normLimits width normDigest norm normRequest)
    {carrierBytes carrierRequestBytes carrierLimits carrierDigest carrier carrierRequest}
    (originalCarrier : OriginalFunctionSpaceCertificate carrierBytes carrierRequestBytes carrierLimits
      carrierDigest carrier carrierRequest)
    {selected resolveDomain resolveValue space result}
    (accepted : original.resolveOriginalFunctionNorm originalCarrier selected resolveDomain resolveValue space =
      some result) :
    selected.Matches normDigest normBytes.length carrierDigest carrierBytes.length norm carrier
      normRequest carrierRequest resolveDomain resolveValue space ∧
      result.source = selected.normSource ∧ result.kind = selected.formula ∧ result.weight = norm.weight ∧
      (result.kind = .energy → space.regularity = .sobolevH1) := by
  unfold resolveOriginalFunctionNorm checkFunctionNorm at accepted
  split at accepted
  · rename_i alignment
    obtain ⟨source, formula, weight⟩ := FunctionNorm.check_source accepted
    have sameWeight : norm.weight = selected.weight := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, sameWeight⟩ := alignment
      exact sameWeight
    exact ⟨alignment, source, formula, weight.trans sameWeight.symm, result.energy_requires_h1⟩
  · contradiction

/-- Reopen both declarations and both independent requests under their selected
source identities. The verifier supplies measured identities and approved lookups. -/
def replayOriginalFunctionNorm (normBytes normRequestBytes carrierBytes carrierRequestBytes : List UInt8)
    (normLimits carrierLimits : Limits) (width : Nat) (selected : FunctionNormSelection)
    (resolveDomain : String → Option Domain) (resolveValue : String → Option VectorType)
    (space : FunctionSpace) : Option (FunctionNorm space) := do
  let norm ← Fields.decodeBytes (normDeclaration? width) normBytes normLimits
  let normRequest ← Fields.decodeBytes (request? selected.normSource.digest) normRequestBytes normLimits
  let carrier ← Fields.decodeBytes functionSpaceDeclaration? carrierBytes carrierLimits
  let carrierRequest ← Fields.decodeBytes (request? selected.carrierSource.digest) carrierRequestBytes carrierLimits
  checkFunctionNorm selected selected.normSource.digest normBytes.length selected.carrierSource.digest
    carrierBytes.length norm carrier normRequest carrierRequest resolveDomain resolveValue space

theorem replayOriginalFunctionNorm_eq_resolve
    {normBytes normRequestBytes normLimits width norm normRequest}
    {carrierBytes carrierRequestBytes carrierLimits carrier carrierRequest}
    {selected : FunctionNormSelection} {resolveDomain resolveValue space}
    (original : OriginalNormCertificate normBytes normRequestBytes normLimits width
      selected.normSource.digest norm normRequest)
    (originalCarrier : OriginalFunctionSpaceCertificate carrierBytes carrierRequestBytes carrierLimits
      selected.carrierSource.digest carrier carrierRequest) :
    replayOriginalFunctionNorm normBytes normRequestBytes carrierBytes carrierRequestBytes
        normLimits carrierLimits width selected resolveDomain resolveValue space =
      original.resolveOriginalFunctionNorm originalCarrier selected resolveDomain resolveValue space := by
  simp [replayOriginalFunctionNorm, OriginalNormCertificate.resolveOriginalFunctionNorm,
    original.decoded, original.request_decoded,
    originalCarrier.decoded, originalCarrier.request_decoded]

/-- A successful replay supplies the exact certificates for the four originals. -/
theorem replayOriginalFunctionNorm_sound
    {normBytes normRequestBytes carrierBytes carrierRequestBytes normLimits carrierLimits width}
    {selected : FunctionNormSelection} {resolveDomain resolveValue space result}
    (accepted : replayOriginalFunctionNorm normBytes normRequestBytes carrierBytes carrierRequestBytes
      normLimits carrierLimits width selected resolveDomain resolveValue space = some result) :
    ∃ norm normRequest carrier carrierRequest,
      ∃ (original : OriginalNormCertificate normBytes normRequestBytes normLimits width
          selected.normSource.digest norm normRequest)
        (originalCarrier : OriginalFunctionSpaceCertificate carrierBytes carrierRequestBytes carrierLimits
          selected.carrierSource.digest carrier carrierRequest),
        original.resolveOriginalFunctionNorm originalCarrier selected resolveDomain resolveValue space = some result := by
  unfold replayOriginalFunctionNorm at accepted
  cases normDecoded : Fields.decodeBytes (normDeclaration? width) normBytes normLimits with
  | none => simp [normDecoded] at accepted
  | some norm =>
    cases requestDecoded : Fields.decodeBytes (request? selected.normSource.digest) normRequestBytes normLimits with
    | none => simp [normDecoded, requestDecoded] at accepted
    | some normRequest =>
      cases carrierDecoded : Fields.decodeBytes functionSpaceDeclaration? carrierBytes carrierLimits with
      | none => simp [normDecoded, requestDecoded, carrierDecoded] at accepted
      | some carrier =>
        cases carrierRequestDecoded : Fields.decodeBytes (request? selected.carrierSource.digest)
            carrierRequestBytes carrierLimits with
        | none => simp [normDecoded, requestDecoded, carrierDecoded, carrierRequestDecoded] at accepted
        | some carrierRequest =>
          exact ⟨norm, normRequest, carrier, carrierRequest, ⟨normDecoded, requestDecoded⟩,
            ⟨carrierDecoded, carrierRequestDecoded⟩, by
              simpa [normDecoded, requestDecoded, carrierDecoded, carrierRequestDecoded] using accepted⟩

/-- For an admitted energy declaration, the same original weight scales the
quadratic integral. The measure, operator and gradient remain explicit inputs. -/
theorem OriginalNormCertificate.resolveOriginalFunctionNorm_energy
    {normBytes normRequestBytes normLimits width normDigest norm normRequest}
    (original : OriginalNormCertificate normBytes normRequestBytes normLimits width normDigest norm normRequest)
    {carrierBytes carrierRequestBytes carrierLimits carrierDigest carrier carrierRequest}
    (originalCarrier : OriginalFunctionSpaceCertificate carrierBytes carrierRequestBytes carrierLimits
      carrierDigest carrier carrierRequest)
    {selected resolveDomain resolveValue space result weight}
    (accepted : original.resolveOriginalFunctionNorm originalCarrier selected resolveDomain resolveValue space =
      some result)
    (energy : selected.formula = .energy) (originalWeight : norm.weight = some weight)
    (measure : MeasureTheory.Measure (Fin 2 → ℝ))
    (operator : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (gradient : (Fin 2 → ℝ) → Fin 2 → ℝ) :
    result.energySquaredValue measure operator gradient =
      some ((weight : ℝ) * ∫ point, (quadraticDiffusionFields operator gradient).density point ∂measure) := by
  obtain ⟨_, _, kind, weight, _⟩ := original.resolveOriginalFunctionNorm_exact originalCarrier accepted
  simp [FunctionNorm.energySquaredValue, kind.trans energy, weight.trans originalWeight]

#print axioms OriginalNormCertificate.resolveOriginalFunctionNorm_exact
#print axioms replayOriginalFunctionNorm_eq_resolve
#print axioms replayOriginalFunctionNorm_sound
#print axioms OriginalNormCertificate.resolveOriginalFunctionNorm_energy

end GeoLean.General.ScientificTypeSource
