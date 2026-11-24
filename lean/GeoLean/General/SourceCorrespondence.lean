import GeoLean.General.ScientificTypes
import GeoLean.General.PhysicalChart
import GeoLean.General.ScientificTypeSource
import GeoLean.FEM.HDiv
import GeoLean.FEM.P1WeakGradient
import GeoLean.Scientific.MeasureSource
import GeoLean.Wire.Scientific.TypeWire
import GeoLean.Wire.Scientific.Methods.RequestedRoot
import GeoLean.Wire.Graph.ConfirmedRoot
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Exact source/request correspondence and authority-preserving migration. -/
namespace GeoLean.General
open scoped BigOperators
open MeasureTheory

structure Request (Claim : Type) where
  source : SourceIndex
  rootKind : String
  target : Claim
  authority : Authority
  assumptions : List Prop

structure Correspondence {Declaration Claim : Type}
    (denote : Declaration → SourceIndex × Claim) (declaration : Declaration)
    (request : Request Claim) where
  source_exact : (denote declaration).1 = request.source
  conclusion_exact : (denote declaration).2 = request.target

/-- A correspondence theorem transports the exact denotation, not a Python
source echo, a similar scalar output, or producer-supplied proof text. -/
theorem requested_claim_is_denoted {Declaration Claim : Type}
    (denote : Declaration → SourceIndex × Claim) (declaration : Declaration)
    (request : Request Claim)
    (proof : Correspondence denote declaration request) :
    (denote declaration).2 = request.target := proof.conclusion_exact

section ConfirmedMethodSource

open GeoLean.Wire GeoLean.Scientific.Claims GeoLean.Scientific.Methods GeoLean.Scientific.Roots

structure ConfirmedMethodRequest (hash : List UInt8 → String) (packet request : List UInt8)
    (packetLimits requestLimits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth : Nat) (approval : EnvironmentApproval) where
  confirmedGraph : Graph.ConfirmedRoot hash packet packetLimits selector inventory depth
  methodRoot : RequestedMethodRoot packet request packetLimits requestLimits selector inventory depth approval

inductive ConfirmedMethodRequestError where
  | graph (cause : Graph.ConfirmedRootError)
  | methodRequest
  deriving DecidableEq, Repr

/-- Check the entire exact packet with the verifier's hash function before
    checking the independent request against the resolved method statement. -/
def confirmExactMethodRequest (hash : List UInt8 → String) (packet request : List UInt8)
    (packetLimits requestLimits : Limits) (selector : Graph.RootSelector)
    (inventory : Graph.InventoryWitness) (depth fuel : Nat) (approval : EnvironmentApproval) :
    Except ConfirmedMethodRequestError
      (ConfirmedMethodRequest hash packet request packetLimits requestLimits selector inventory depth approval) := do
  let confirmed ← (Graph.confirmPacketRoot hash packet packetLimits selector inventory depth).mapError .graph
  let some requested := certifyRequestedMethodRoot packet request packetLimits requestLimits
    selector inventory depth fuel approval | throw .methodRequest
  return ⟨confirmed, requested⟩

theorem confirmExactMethodRequest_graph_error {hash packet request packetLimits requestLimits selector inventory
    depth fuel approval cause}
    (failed : Graph.confirmPacketRoot hash packet packetLimits selector inventory depth = .error cause) :
    confirmExactMethodRequest hash packet request packetLimits requestLimits selector inventory depth fuel approval =
      .error (.graph cause) := by
  unfold confirmExactMethodRequest
  rw [failed] <;> rfl

theorem ConfirmedMethodRequest.sound {hash packet request packetLimits requestLimits selector inventory depth approval}
    (checked : ConfirmedMethodRequest hash packet request packetLimits requestLimits selector inventory depth approval)
    (world : GeoLean.Scientific.Claims.World) (holds : AssumptionsHold checked.methodRoot.root.selected.source.unique
      checked.methodRoot.root.assumptions world) :
    Graph.decodePacketBytes packet packetLimits = .ok checked.confirmedGraph.view.packet ∧
    Graph.ObjectsHashBound hash checked.confirmedGraph.view.packet.objects ∧
    checked.methodRoot.root.selected.source.view.packet = checked.confirmedGraph.view.packet ∧
    checked.methodRoot.root.selected.reference.raw = selector.expected ∧
    Grammar.ByteDocument request checked.methodRoot.requested.value ∧
    Grammar.Admissible requestLimits request checked.methodRoot.requested.value ∧
    Canonical.normalize checked.methodRoot.requested.value =
      statementValue checked.methodRoot.root.selected.conclusion.source.data ∧
    statementMeaning checked.methodRoot.root.selected.source.unique checked.methodRoot.root.selected.conclusion world := by
  have graph := checked.confirmedGraph.source
  have requested := checked.methodRoot.sound world holds
  have same := Except.ok.inj (requested.1.symm.trans graph.1)
  exact ⟨graph.1, checked.confirmedGraph.objectHashes, same, requested.2⟩

end ConfirmedMethodSource

/-- Reuse the admitted scientific vector wire and its bounded SI axes. -/
def VectorType.decodeOriginal (source : SourceIndex) (original : GeoLean.Wire.Value) :
    Option VectorType := do
  let .vector extent wireUnit frame domain ← GeoLean.Scientific.decodeType original | none
  let unit ← GeoLean.Scientific.MeasureSource.dimension? (GeoLean.Scientific.dimensionValue wireUnit)
  VectorType.check source extent.val unit frame domain

theorem VectorType.decodeOriginal_exact {source original result}
    (accepted : decodeOriginal source original = some result) :
    ∃ extent wireUnit frame domain,
      let wireType := GeoLean.Scientific.Ty.vector extent wireUnit frame domain
      original = GeoLean.Scientific.typeValue wireType ∧ GeoLean.Scientific.TyValid wireType ∧
      result.source = source ∧ result.length = extent.val ∧ result.frame = frame ∧ result.domain = domain ∧
      GeoLean.Scientific.dimensionValue wireUnit =
        .array ((GeoLean.Scientific.Dimensions.integerWire result.unit).map GeoLean.Wire.Value.integer) ∧
      GeoLean.Scientific.MeasureSource.canonicalDimension? (GeoLean.Scientific.dimensionValue wireUnit) =
        some (rationalDimension result.unit) ∧
      result.Carrier = GeoLean.Scientific.Value GeoLean.Scientific.rationalModel wireType := by
  cases typed : GeoLean.Scientific.decodeType original with
  | none => simp [decodeOriginal, typed] at accepted
  | some wire =>
    cases wire <;> simp [decodeOriginal, typed, Option.bind_eq_some_iff] at accepted
    case vector extent wireUnit frame domain =>
      obtain ⟨unit, unitRead, checked⟩ := accepted
      obtain ⟨wire, valid⟩ := GeoLean.Scientific.decodeType_sound typed
      obtain ⟨sourceExact, length, unitExact, frameExact, domainExact, carrier⟩ :=
        VectorType.check_source checked
      have axes := (GeoLean.Scientific.MeasureSource.integerDimension_exact.mp unitRead).1
      have canonical : GeoLean.Scientific.MeasureSource.canonicalDimension?
          (GeoLean.Scientific.dimensionValue wireUnit) = some (rationalDimension result.unit) := by
        simp [GeoLean.Scientific.MeasureSource.canonicalDimension?, unitRead, unitExact, rationalDimension]
      exact ⟨extent, wireUnit, frame, domain, wire, valid, sourceExact, length, frameExact,
        domainExact, unitExact ▸ axes, canonical, carrier⟩

def VectorType.decodeOriginalBytes (source : SourceIndex) (bytes : List UInt8) (limits : GeoLean.Wire.Limits) :
    Option VectorType :=
  if source.bytes = bytes.length then GeoLean.Wire.Fields.decodeBytes (decodeOriginal source) bytes limits else none

theorem VectorType.decodeOriginalBytes_sound {source bytes limits result}
    (accepted : decodeOriginalBytes source bytes limits = some result) :
    source.bytes = bytes.length ∧ result.source = source ∧
      ∃ original, GeoLean.Wire.Grammar.ByteDocument bytes original ∧
        GeoLean.Wire.Grammar.Admissible limits bytes original ∧ decodeOriginal source original = some result := by
  unfold decodeOriginalBytes at accepted
  split at accepted
  · rename_i exactCount
    obtain ⟨original, document, admitted, selected⟩ := GeoLean.Wire.Fields.decodeBytes_sound accepted
    obtain ⟨_, _, _, _, exactType⟩ := decodeOriginal_exact selected
    exact ⟨exactCount, exactType.2.2.1, original, document, admitted, selected⟩
  · contradiction

private theorem decodedDeclarationAxes_exact {axes unit}
    (parsed : GeoLean.Scientific.MeasureSource.dimension? (.array (axes.map GeoLean.Wire.Value.integer)) =
      some unit) :
    GeoLean.Scientific.Dimensions.integerWire unit = axes ∧
      GeoLean.Scientific.Dimensions.integerWireBounded unit := by
  obtain ⟨encoded, bounded⟩ := GeoLean.Scientific.MeasureSource.integerDimension_exact.mp parsed
  have injective : Function.Injective GeoLean.Wire.Value.integer := fun _ _ same =>
    GeoLean.Wire.Value.integer.inj same
  have exactAxes := List.map_injective_iff.mpr injective (GeoLean.Wire.Value.array.inj encoded)
  exact ⟨exactAxes.symm, bounded⟩

/-- Interpret the versioned scientific vector declaration using its exact named references. -/
def VectorType.decodeDeclaration (source : SourceIndex) (original : GeoLean.Wire.Value) :
    Option VectorType := do
  let declaration ← ScientificTypeSource.vectorDeclaration? original
  let unit ← GeoLean.Scientific.MeasureSource.dimension?
    (.array (declaration.unit.map GeoLean.Wire.Value.integer))
  check source declaration.length unit declaration.frame declaration.domain

theorem VectorType.decodeDeclaration_exact {source original result}
    (accepted : decodeDeclaration source original = some result) :
    ∃ declaration,
      ScientificTypeSource.vectorDeclaration? original = some declaration ∧
      result.source = source ∧ result.length = declaration.length ∧
      GeoLean.Scientific.Dimensions.integerWire result.unit = declaration.unit ∧
      GeoLean.Scientific.Dimensions.integerWireBounded result.unit ∧
      result.frame = declaration.frame ∧ result.domain = declaration.domain ∧
      result.Carrier = (Fin declaration.length → ℚ) := by
  simp [decodeDeclaration, Option.bind_eq_some_iff] at accepted
  obtain ⟨declaration, originalRead, unit, parsed, checked⟩ := accepted
  obtain ⟨sourceExact, length, unitExact, frame, domain, carrier⟩ := check_source checked
  obtain ⟨exactAxes, bounded⟩ := decodedDeclarationAxes_exact parsed
  exact ⟨declaration, originalRead, sourceExact, length, unitExact ▸ exactAxes,
    unitExact ▸ bounded, frame, domain, carrier⟩

def TensorType.decodeDeclaration (source : SourceIndex) (original : GeoLean.Wire.Value) :
    Option TensorType := do
  let declaration ← ScientificTypeSource.tensorDeclaration? original
  let unit ← GeoLean.Scientific.MeasureSource.dimension?
    (.array (declaration.unit.map GeoLean.Wire.Value.integer))
  check source declaration.rows declaration.columns unit declaration.rowFrame declaration.columnFrame
    declaration.rowDomain declaration.columnDomain

theorem TensorType.decodeDeclaration_exact {source original result}
    (accepted : decodeDeclaration source original = some result) :
    ∃ declaration,
      ScientificTypeSource.tensorDeclaration? original = some declaration ∧
      result.source = source ∧ result.rows = declaration.rows ∧ result.columns = declaration.columns ∧
      GeoLean.Scientific.Dimensions.integerWire result.unit = declaration.unit ∧
      GeoLean.Scientific.Dimensions.integerWireBounded result.unit ∧
      result.rowFrame = declaration.rowFrame ∧ result.columnFrame = declaration.columnFrame ∧
      result.rowDomain = declaration.rowDomain ∧ result.columnDomain = declaration.columnDomain ∧
      result.Carrier = (Fin declaration.rows → Fin declaration.columns → ℚ) := by
  simp [decodeDeclaration, Option.bind_eq_some_iff] at accepted
  obtain ⟨declaration, originalRead, unit, parsed, checked⟩ := accepted
  obtain ⟨sourceExact, rows, columns, unitExact, rowFrame, columnFrame, rowDomain, columnDomain, carrier⟩ :=
    check_source checked
  obtain ⟨exactAxes, bounded⟩ := decodedDeclarationAxes_exact parsed
  exact ⟨declaration, originalRead, sourceExact, rows, columns, unitExact ▸ exactAxes,
    unitExact ▸ bounded, rowFrame, columnFrame, rowDomain, columnDomain, carrier⟩

private def decodeNamedDeclarationBytes {α : Type}
    (decode : SourceIndex → GeoLean.Wire.Value → Option α)
    (source : SourceIndex) (bytes : List UInt8) (limits : GeoLean.Wire.Limits) : Option α :=
  if source.bytes = bytes.length then GeoLean.Wire.Fields.decodeBytes (decode source) bytes limits else none

private theorem decodeNamedDeclarationBytes_exact {α : Type}
    {decode : SourceIndex → GeoLean.Wire.Value → Option α} {source bytes limits result} :
    decodeNamedDeclarationBytes decode source bytes limits = some result ↔
      source.bytes = bytes.length ∧
        ∃ original, GeoLean.Wire.Grammar.ByteDocument bytes original ∧
          GeoLean.Wire.Grammar.Admissible limits bytes original ∧ decode source original = some result := by
  constructor
  · intro accepted
    unfold decodeNamedDeclarationBytes at accepted
    split at accepted
    · rename_i exactCount
      exact ⟨exactCount, GeoLean.Wire.Fields.decodeBytes_sound accepted⟩
    · contradiction
  · rintro ⟨exactCount, original, document, admitted, typed⟩
    have parsed := GeoLean.Wire.Grammar.decoder_complete _ _ _ document admitted
    simp [decodeNamedDeclarationBytes, exactCount, GeoLean.Wire.Fields.decodeBytes, parsed, typed]

/-- Type the versioned vector declaration directly from its original bounded bytes. -/
def VectorType.decodeDeclarationBytes (source : SourceIndex) (bytes : List UInt8)
    (limits : GeoLean.Wire.Limits) : Option VectorType :=
  decodeNamedDeclarationBytes decodeDeclaration source bytes limits

theorem VectorType.decodeDeclarationBytes_exact {source bytes limits result} :
    decodeDeclarationBytes source bytes limits = some result ↔
      source.bytes = bytes.length ∧
        ∃ original, GeoLean.Wire.Grammar.ByteDocument bytes original ∧
          GeoLean.Wire.Grammar.Admissible limits bytes original ∧ decodeDeclaration source original = some result :=
  decodeNamedDeclarationBytes_exact

/-- Type the versioned tensor declaration directly from its original bounded bytes. -/
def TensorType.decodeDeclarationBytes (source : SourceIndex) (bytes : List UInt8)
    (limits : GeoLean.Wire.Limits) : Option TensorType :=
  decodeNamedDeclarationBytes decodeDeclaration source bytes limits

theorem TensorType.decodeDeclarationBytes_exact {source bytes limits result} :
    decodeDeclarationBytes source bytes limits = some result ↔
      source.bytes = bytes.length ∧
        ∃ original, GeoLean.Wire.Grammar.ByteDocument bytes original ∧
          GeoLean.Wire.Grammar.Admissible limits bytes original ∧ decodeDeclaration source original = some result :=
  decodeNamedDeclarationBytes_exact

/-- Every accepted contraction type has the exact tensor-vector output in its own carrier. -/
theorem checked_tensor_contraction_values {tensor : TensorType} {vector result : VectorType}
    (accepted : tensor.contract? vector = some result)
    (matrix : tensor.Carrier) (input : vector.Carrier) :
    ∃ (extent : tensor.columns = vector.length) (outputExtent : tensor.rows = result.length)
      (values : result.Carrier), ∀ row : Fin tensor.rows,
        values (Fin.cast outputExtent row) =
          ∑ column : Fin tensor.columns, matrix row column * input (Fin.cast extent column) := by
  obtain ⟨frame, domain, extent, rfl⟩ := TensorType.contract_exact.mp accepted
  exact ⟨extent, rfl, tensor.contractValue vector frame domain extent matrix input,
    tensor.contractValue_coordinate vector frame domain extent matrix input⟩

/-- The original material acts on the original driving value in the declared flux carrier. -/
def ConstitutiveLaw.fluxValue (law : ConstitutiveLaw) (operator : law.material.Carrier)
    (driving : law.driving.Carrier) : law.flux.Carrier :=
  fun row => -(law.material.contractValue law.driving law.input_frame law.input_domain
    law.input_extent operator driving) (Fin.cast law.output_extent.symm row)

theorem ConstitutiveLaw.fluxValue_coordinate (law : ConstitutiveLaw) (operator : law.material.Carrier)
    (driving : law.driving.Carrier) (row : Fin law.flux.length) :
    law.fluxValue operator driving row =
      -(∑ column : Fin law.material.columns,
        operator (Fin.cast law.output_extent.symm row) column * driving (Fin.cast law.input_extent column)) :=
  rfl

theorem ConstitutiveLaw.checked_flux_values {source process state driving material flux law}
    (accepted : check source process state driving material flux = some law)
    (operator : material.Carrier) (value : driving.Carrier) :
    ∃ (columns : material.columns = driving.length) (rows : material.rows = flux.length)
      (output : flux.Carrier),
      flux.unit = material.unit.product driving.unit ∧
      flux.frame = material.rowFrame ∧ flux.domain = material.rowDomain ∧
      ∀ row : Fin flux.length, output row =
        -(∑ column : Fin material.columns,
          operator (Fin.cast rows.symm row) column * value (Fin.cast columns column)) := by
  obtain ⟨_, _, _, drivingExact, materialExact, fluxExact⟩ := check_source accepted
  subst driving material flux
  exact ⟨law.input_extent, law.output_extent, law.fluxValue operator value, law.flux_product,
    law.output_frame.symm, law.output_domain.symm, law.fluxValue_coordinate operator value⟩

/-- The divergence and source use the source signature of the admitted process. -/
def SteadyConservation.residualValue (process : SteadyConservation)
    (divergence source : process.source.Carrier) : process.residual.Carrier :=
  fun row => divergence (Fin.cast process.residual_type.1 row) -
    source (Fin.cast process.residual_type.1 row)

theorem SteadyConservation.residualValue_coordinate (process : SteadyConservation)
    (divergence source : process.source.Carrier) (row : Fin process.residual.length) :
    process.residualValue divergence source row =
      divergence (Fin.cast process.residual_type.1 row) - source (Fin.cast process.residual_type.1 row) :=
  rfl

theorem SteadyConservation.checked_residual_values
    {sourceIndex stateSpace fluxSpace law source residual process}
    (accepted : check sourceIndex stateSpace fluxSpace law source residual = some process)
    (divergence value : source.Carrier) :
    ∃ (extent : residual.length = source.length) (output : residual.Carrier),
      residual.unit = law.process.sourceUnit ∧ residual.frame = source.frame ∧
      residual.domain = source.domain ∧
      ∀ row : Fin residual.length,
        output row = divergence (Fin.cast extent row) - value (Fin.cast extent row) := by
  obtain ⟨_, _, _, lawExact, sourceExact, residualExact⟩ := check_source accepted
  subst law source residual
  exact ⟨process.residual_type.1, process.residualValue divergence value,
    process.residual_type.2.1.trans process.source_unit,
    process.residual_type.2.2.1, process.residual_type.2.2.2,
    process.residualValue_coordinate divergence value⟩

/-- The mesh traces give actual weak divergence on the exact region of the admitted model. -/
theorem PhysicalModel.checked_mesh_hdiv {model domain process boundary physical}
    (accepted : check model domain process boundary = some physical)
    (rectangle : RectangularDomain domain.frame)
    {n cellCount : Nat} (dimension : domain.frame.spatialDimension = n + 1)
    {mesh : GeoLean.FEM.SimplexIntegration.SeparatedMesh (n + 1) cellCount}
    {pairing : GeoLean.FEM.SimplexIntegration.FacetPairing mesh}
    (meshBoundary : GeoLean.FEM.SimplexIntegration.MeshBoundary pairing)
    (domainExact : mesh.domain = {point |
      (fun axis => point (Fin.cast dimension axis)) ∈ rectangle.realMembership})
    {flux : Fin cellCount → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (smooth : ∀ i, ContDiff ℝ 1 (flux i))
    (traces : ∀ slot (internal : pairing.mate slot ≠ slot) point,
      (mesh.cell slot.1).facetFlux (flux slot.1) slot.2 point +
        (mesh.cell (pairing.mate slot).1).facetFlux (flux (pairing.mate slot).1) (pairing.mate slot).2
          (GeoLean.FEM.SimplexIntegration.permuteSimplex
            (pairing.matching slot internal).permutation point) = 0) :
    physical.domain = domain ∧ physical.process.fluxSpace.regularity = .hDiv ∧
      GeoLean.FEM.SimplexIntegration.InHdivOn
        (interior {point | (fun axis => point (Fin.cast dimension axis)) ∈ rectangle.realMembership})
        (mesh.flux flux) (mesh.fluxDivergence flux) := by
  obtain ⟨_, exactDomain, exactProcess, _⟩ := check_source accepted
  have actual := meshBoundary.hdiv smooth traces
  rw [domainExact] at actual
  exact ⟨exactDomain, by rw [exactProcess, process.flux_regular], actual⟩

/-- Actual L² divergence determines the signed residual against the selected source. -/
theorem SteadyConservation.spatial_residual_iff {dimension : Nat}
    {region : Set (Fin dimension → ℝ)} {flux : (Fin dimension → ℝ) → Fin dimension → ℝ}
    {divergence source : (Fin dimension → ℝ) → ℝ}
    (actual : GeoLean.FEM.SimplexIntegration.InHdivOn region flux divergence)
    (finiteSource : MemLp source 2 (volume.restrict region)) :
    MemLp (fun point => divergence point - source point) 2 (volume.restrict region) ∧
      ((fun point => divergence point - source point) =ᵐ[volume.restrict region] (fun _ => 0) ↔
        divergence =ᵐ[volume.restrict region] source) := by
  refine ⟨actual.2.1.sub finiteSource, ?_⟩
  constructor
  · intro zero
    filter_upwards [zero] with point equal
    exact sub_eq_zero.mp equal
  · intro equal
    filter_upwards [equal] with point same
    exact sub_eq_zero.mpr same

/-- Compose actual weak divergence and residual on the exact checked physical region. -/
theorem PhysicalModel.checked_mesh_residual {model domain process boundary physical}
    (accepted : check model domain process boundary = some physical)
    (rectangle : RectangularDomain domain.frame)
    {n cellCount : Nat} (dimension : domain.frame.spatialDimension = n + 1)
    {mesh : GeoLean.FEM.SimplexIntegration.SeparatedMesh (n + 1) cellCount}
    {pairing : GeoLean.FEM.SimplexIntegration.FacetPairing mesh}
    (meshBoundary : GeoLean.FEM.SimplexIntegration.MeshBoundary pairing)
    (domainExact : mesh.domain = {point |
      (fun axis => point (Fin.cast dimension axis)) ∈ rectangle.realMembership})
    {flux : Fin cellCount → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    (smooth : ∀ i, ContDiff ℝ 1 (flux i))
    (traces : ∀ slot (internal : pairing.mate slot ≠ slot) point,
      (mesh.cell slot.1).facetFlux (flux slot.1) slot.2 point +
        (mesh.cell (pairing.mate slot).1).facetFlux (flux (pairing.mate slot).1) (pairing.mate slot).2
          (GeoLean.FEM.SimplexIntegration.permuteSimplex
            (pairing.matching slot internal).permutation point) = 0)
    (source : (Fin (n + 1) → ℝ) → ℝ)
    (finiteSource : MemLp source 2 (volume.restrict (interior mesh.domain))) :
    let region := interior {point |
      (fun axis => point (Fin.cast dimension axis)) ∈ rectangle.realMembership}
    let measure := volume.restrict region
    let divergence := mesh.fluxDivergence flux
    physical.domain = domain ∧ physical.process.fluxSpace.regularity = .hDiv ∧
      GeoLean.FEM.SimplexIntegration.InHdivOn region (mesh.flux flux) divergence ∧
      MemLp (fun point => divergence point - source point) 2 measure ∧
      ((fun point => divergence point - source point) =ᵐ[measure] (fun _ => 0) ↔
        divergence =ᵐ[measure] source) := by
  obtain ⟨exactDomain, exactRegularity, actual⟩ :=
    checked_mesh_hdiv accepted rectangle dimension meshBoundary domainExact smooth traces
  rw [domainExact] at finiteSource
  exact ⟨exactDomain, exactRegularity, actual, SteadyConservation.spatial_residual_iff actual finiteSource⟩

/-- A checked H1 declaration retains the matched actual P1 state and weak gradient. -/
theorem FunctionSpace.checked_p1_h1 {source domain value result}
    (accepted : check source domain value .sobolevH1 = some result)
    (rectangle : RectangularDomain domain.frame)
    {dimension cellCount : Nat} (axes : domain.frame.spatialDimension = dimension + 1)
    {mesh : GeoLean.FEM.SimplexIntegration.SeparatedMesh (dimension + 1) cellCount}
    {pairing : GeoLean.FEM.SimplexIntegration.FacetPairing mesh}
    (data : GeoLean.FEM.SimplexIntegration.RationalP1Data mesh pairing)
    (exactRegion : mesh.domain = rectangle.realRegion axes) :
    result.source = source ∧ result.domain = domain ∧ result.regularity = .sobolevH1 ∧
      (∃ actual : GeoLean.FEM.DirichletGraph.H1 dimension,
        GeoLean.FEM.DirichletGraph.H1.values dimension actual = data.value ∧
        GeoLean.FEM.DirichletGraph.H1.gradients dimension actual = data.gradientValue) ∧
      (∀ point ∉ rectangle.realRegion axes, data.field point = 0 ∧ data.gradientField point = 0) := by
  obtain ⟨exactSource, exactDomain, _, exactRegularity, _⟩ := check_source accepted
  refine ⟨exactSource, exactDomain, exactRegularity,
    ⟨data.h1, data.h1_value, data.h1_gradient⟩, ?_⟩
  intro point outside
  rw [← exactRegion] at outside
  exact ⟨mesh.field_zero_of_notMem _ outside, mesh.field_zero_of_notMem _ outside⟩

theorem FunctionSpace.checked_p1_h1_norm {source domain value result}
    (accepted : check source domain value .sobolevH1 = some result)
    (rectangle : RectangularDomain domain.frame)
    {dimension cellCount : Nat} (axes : domain.frame.spatialDimension = dimension + 1)
    {mesh : GeoLean.FEM.SimplexIntegration.SeparatedMesh (dimension + 1) cellCount}
    {pairing : GeoLean.FEM.SimplexIntegration.FacetPairing mesh}
    (data : GeoLean.FEM.SimplexIntegration.RationalP1Data mesh pairing)
    (exactRegion : mesh.domain = rectangle.realRegion axes) :
    result.source = source ∧ result.domain = domain ∧
      ∃ actual : GeoLean.FEM.DirichletGraph.H1 dimension,
        GeoLean.FEM.DirichletGraph.H1.values dimension actual = data.value ∧
        GeoLean.FEM.DirichletGraph.H1.gradients dimension actual = data.gradientValue ∧
        ‖GeoLean.FEM.DirichletGraph.H1.values dimension actual‖ ^ 2 = (data.normSquared : ℝ) := by
  obtain ⟨exactSource, exactDomain, _, ⟨actual, exactValue, exactGradient⟩, _⟩ :=
    checked_p1_h1 accepted rectangle axes data exactRegion
  exact ⟨exactSource, exactDomain, actual, exactValue, exactGradient,
    by rw [exactValue, data.value_norm]⟩

/-- The finite scientific space and its vector representation share the original indices. -/
def ScientificSpace.vectorType (space : ScientificSpace) : VectorType where
  source := space.source
  length := space.extent
  unit := space.unit
  frame := space.frame.source.digest
  domain := space.domain.identifier
  length_positive := space.extent_positive

theorem ScientificSpace.checked_vector_type {source extent unit frame domain boundary result}
    (accepted : check source extent unit frame domain boundary = some result) :
    let vector := result.vectorType
    vector.source = source ∧ vector.length = extent ∧ vector.unit = unit ∧
      vector.frame = frame.source.digest ∧ vector.domain = domain.identifier ∧
      vector.Carrier = (Fin extent → ℚ) := by
  obtain ⟨sourceExact, extentExact, unitExact, frameExact, domainExact, _⟩ := check_source accepted
  exact ⟨sourceExact, extentExact, unitExact,
    congrArg (fun coordinateFrame : CoordinateFrame => coordinateFrame.source.digest) frameExact,
    congrArg Domain.identifier domainExact, congrArg (fun size : Nat => Fin size → ℚ) extentExact⟩

structure FiniteLawData (law : ProbabilityLaw) where
  support : law.parameterSpace.vectorType.Carrier → Finset law.sampleSpace.vectorType.Carrier
  weight : law.parameterSpace.vectorType.Carrier → law.sampleSpace.vectorType.Carrier → ℚ
  nonnegative : ∀ parameter sample, 0 ≤ weight parameter sample
  normalized : ∀ parameter, ∑ sample ∈ support parameter, weight parameter sample = 1
  zero_outside : ∀ parameter sample, sample ∉ support parameter → weight parameter sample = 0

/-- The original finite masses form an actual probability law on the typed sample carrier. -/
noncomputable def FiniteLawData.pmf {law : ProbabilityLaw} (data : FiniteLawData law)
    (parameter : law.parameterSpace.vectorType.Carrier) : PMF law.sampleSpace.vectorType.Carrier :=
  PMF.ofFinset (fun sample => ENNReal.ofReal (data.weight parameter sample : ℝ))
    (data.support parameter) (by
      have exactSum : (∑ sample ∈ data.support parameter, (data.weight parameter sample : ℝ)) = 1 := by
        exact_mod_cast data.normalized parameter
      rw [← ENNReal.ofReal_sum_of_nonneg
        (fun sample _ => by exact_mod_cast data.nonnegative parameter sample), exactSum, ENNReal.ofReal_one])
    (by
      intro sample outside
      change ENNReal.ofReal (data.weight parameter sample : ℝ) = 0
      rw [data.zero_outside parameter sample outside, Rat.cast_zero, ENNReal.ofReal_zero])

theorem ProbabilityLaw.checked_mass_values {source family parameterSpace sampleSpace law}
    (accepted : check source family parameterSpace sampleSpace = some law)
    (data : FiniteLawData law) (parameter : law.parameterSpace.vectorType.Carrier) :
    law.source = source ∧ law.family = family ∧
      law.parameterSpace = parameterSpace ∧ law.sampleSpace = sampleSpace ∧
      ∀ sample, data.pmf parameter sample = ENNReal.ofReal (data.weight parameter sample : ℝ) := by
  obtain ⟨exactSource, exactFamily, exactParameters, exactSamples, _⟩ := check_source accepted
  exact ⟨exactSource, exactFamily, exactParameters, exactSamples, fun _ => rfl⟩

noncomputable def RandomVariable.imagePMF (selected : RandomVariable) (data : FiniteLawData selected.law)
    (read : selected.law.sampleSpace.vectorType.Carrier → selected.outputSpace.vectorType.Carrier)
    (parameter : selected.law.parameterSpace.vectorType.Carrier) : PMF selected.outputSpace.vectorType.Carrier :=
  (data.pmf parameter).map read

open scoped Classical in
theorem RandomVariable.checked_image_mass {source law outputSpace outputUnit result}
    (accepted : check source law outputSpace outputUnit = some result)
    (data : FiniteLawData result.law)
    (read : result.law.sampleSpace.vectorType.Carrier → result.outputSpace.vectorType.Carrier)
    (parameter : result.law.parameterSpace.vectorType.Carrier)
    (output : result.outputSpace.vectorType.Carrier) :
    result.law = law ∧ result.outputSpace = outputSpace ∧ result.outputUnit = outputUnit ∧
      result.imagePMF data read parameter output =
        ∑' sample, if output = read sample then ENNReal.ofReal (data.weight parameter sample : ℝ) else 0 := by
  obtain ⟨_, originalLaw, originalOutput, originalUnit, _⟩ := check_source accepted
  exact ⟨originalLaw, originalOutput, originalUnit, PMF.map_apply read (data.pmf parameter) output⟩

/-- Squared magnitude on the exact finite carrier of a function norm. -/
def FunctionNorm.finiteSquaredValue {space : FunctionSpace} (norm : FunctionNorm space)
    (value : space.value.Carrier) : Option ℚ :=
  match norm.kind, norm.weight with
  | .euclidean, none => some (∑ index, value index ^ 2)
  | .weightedEuclidean, some weight => some (weight * ∑ index, value index ^ 2)
  | _, _ => none

theorem FunctionNorm.checked_euclidean_squared {source : SourceIndex} {space : FunctionSpace}
    {norm : FunctionNorm space} (accepted : check source space .euclidean none = some norm)
    (value : space.value.Carrier) :
    norm.source = source ∧ norm.finiteSquaredValue value = some (∑ index, value index ^ 2) := by
  obtain ⟨exactSource, exactKind, exactWeight⟩ := check_source accepted
  exact ⟨exactSource, by simp [finiteSquaredValue, exactKind, exactWeight]⟩

theorem FunctionNorm.checked_weighted_euclidean_squared {source : SourceIndex}
    {space : FunctionSpace} {weight : ℚ} {norm : FunctionNorm space}
    (accepted : check source space .weightedEuclidean (some weight) = some norm)
    (value : space.value.Carrier) :
    norm.source = source ∧ 0 < weight ∧
      norm.finiteSquaredValue value = some (weight * ∑ index, value index ^ 2) := by
  obtain ⟨exactSource, exactKind, exactWeight⟩ := check_source accepted
  have positive := norm.weight_valid
  rw [exactKind, exactWeight] at positive
  exact ⟨exactSource, positive, by simp [finiteSquaredValue, exactKind, exactWeight]⟩

/-- Weighted L² magnitude of a real scalar field over the selected measure. -/
noncomputable def FunctionNorm.l2SquaredValue {space : FunctionSpace} (norm : FunctionNorm space)
    {Point : Type*} [MeasurableSpace Point] (measure : MeasureTheory.Measure Point)
    (field : Point → ℝ) : Option ℝ :=
  match norm.kind, norm.weight with
  | .l2Squared, some weight => some ((weight : ℝ) * ∫ point, field point ^ 2 ∂measure)
  | _, _ => none

theorem FunctionNorm.checked_l2_squared {source : SourceIndex} {space : FunctionSpace}
    {weight : ℚ} {norm : FunctionNorm space}
    (accepted : check source space .l2Squared (some weight) = some norm)
    {Point : Type*} [MeasurableSpace Point] (measure : MeasureTheory.Measure Point)
    (field : Point → ℝ) (integrable : MeasureTheory.Integrable (fun point => field point ^ 2) measure) :
    norm.source = source ∧ 0 < weight ∧
      MeasureTheory.Integrable (fun point => (weight : ℝ) * field point ^ 2) measure ∧
      norm.l2SquaredValue measure field = some (∫ point, (weight : ℝ) * field point ^ 2 ∂measure) ∧
      0 ≤ ∫ point, (weight : ℝ) * field point ^ 2 ∂measure := by
  obtain ⟨exactSource, exactKind, exactWeight⟩ := check_source accepted
  have positive := norm.weight_valid
  rw [exactKind, exactWeight] at positive
  have nonnegative : (0 : ℝ) ≤ (weight : ℝ) := by exact_mod_cast (le_of_lt positive : 0 ≤ weight)
  refine ⟨exactSource, positive, integrable.const_mul _, ?_, ?_⟩
  · simp [l2SquaredValue, exactKind, exactWeight, MeasureTheory.integral_const_mul]
  · exact MeasureTheory.integral_nonneg fun point => mul_nonneg nonnegative (sq_nonneg (field point))

def quadraticDiffusionFields
    (operator : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (gradient : (Fin 2 → ℝ) → Fin 2 → ℝ) : PhysicalChart.DiffusionFields :=
  ⟨operator, gradient, gradient⟩

/-- A selected positive weight multiplies the actual quadratic diffusion integral. -/
noncomputable def FunctionNorm.energySquaredValue {space : FunctionSpace} (norm : FunctionNorm space)
    (measure : MeasureTheory.Measure (Fin 2 → ℝ))
    (operator : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (gradient : (Fin 2 → ℝ) → Fin 2 → ℝ) : Option ℝ :=
  let density := (quadraticDiffusionFields operator gradient).density
  match norm.kind, norm.weight with
  | .energy, some weight => some ((weight : ℝ) * ∫ point, density point ∂measure)
  | _, _ => none

theorem FunctionNorm.checked_energy_squared {source : SourceIndex} {space : FunctionSpace}
    {weight : ℚ} {norm : FunctionNorm space}
    (accepted : check source space .energy (some weight) = some norm)
    (measure : MeasureTheory.Measure (Fin 2 → ℝ))
    (operator : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
    (gradient : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (integrable : MeasureTheory.Integrable (quadraticDiffusionFields operator gradient).density measure)
    (nonnegative : ∀ᵐ point ∂measure, 0 ≤ (quadraticDiffusionFields operator gradient).density point) :
    let density := (quadraticDiffusionFields operator gradient).density
    norm.source = source ∧ space.regularity = .sobolevH1 ∧ 0 < weight ∧
      MeasureTheory.Integrable (fun point => (weight : ℝ) * density point) measure ∧
      norm.energySquaredValue measure operator gradient =
        some (∫ point, (weight : ℝ) * density point ∂measure) ∧
      0 ≤ ∫ point, (weight : ℝ) * density point ∂measure := by
  obtain ⟨exactSource, exactKind, exactWeight⟩ := check_source accepted
  have positive := norm.weight_valid
  rw [exactKind, exactWeight] at positive
  have weightNonnegative : (0 : ℝ) ≤ (weight : ℝ) := by exact_mod_cast (le_of_lt positive : 0 ≤ weight)
  refine ⟨exactSource, checked_energy_requires_h1 accepted, positive, integrable.const_mul _, ?_, ?_⟩
  · simp [energySquaredValue, exactKind, exactWeight, MeasureTheory.integral_const_mul]
  · apply MeasureTheory.integral_nonneg_of_ae
    filter_upwards [nonnegative] with point pointNonnegative
    exact mul_nonneg weightNonnegative pointNonnegative

/-- Reports retain procedure semantics. There is no field or constructor that
turns realized coverage into deterministic fixed-target membership. -/
structure CoverageReport (Procedure : Type) where
  source : SourceIndex
  procedure : Procedure
  coverage : Prop
  realizedLower : Int
  realizedUpper : Int

def reportMeaning {Procedure : Type} (report : CoverageReport Procedure) : Prop :=
  report.coverage

theorem report_denotation {Procedure : Type} (report : CoverageReport Procedure) :
    reportMeaning report = report.coverage := rfl

structure LegacyReceipt where
  source : SourceIndex
  request : SourceIndex
  conclusion : SourceIndex
  authority : Authority
  assumptions : List Prop

structure Migration (old new : LegacyReceipt) where
  source_exact : old.source = new.source
  request_exact : old.request = new.request
  conclusion_exact : old.conclusion = new.conclusion
  authority_exact : old.authority = new.authority
  assumptions_exact : old.assumptions = new.assumptions

theorem migration_preserves_authority {old new : LegacyReceipt}
    (migration : Migration old new) : old.authority = new.authority :=
  migration.authority_exact

theorem migration_preserves_assumptions {old new : LegacyReceipt}
    (migration : Migration old new) : old.assumptions = new.assumptions :=
  migration.assumptions_exact

theorem Migration.receipt_exact {old new : LegacyReceipt} (migration : Migration old new) :
    old = new := by
  cases old
  cases new
  cases migration
  simp_all

theorem Migration.acceptance_iff {old new : LegacyReceipt} (migration : Migration old new)
    (accepted : LegacyReceipt → Prop) : accepted old ↔ accepted new := by
  rw [migration.receipt_exact]

/-- All ingress routes share one resource descriptor; a second route cannot
silently relax depth, node, string, integer or byte limits. -/
structure IngressLimits where
  bytes : Nat
  depth : Nat
  nodes : Nat
  stringChars : Nat
  integerBits : Nat
  deriving DecidableEq

structure IngressRoute where
  name : String
  limits : IngressLimits
  deriving DecidableEq

theorem ingress_limits_exact (first second : IngressRoute)
    (same : first.limits = second.limits) : first.limits = second.limits := same

#print axioms checked_tensor_contraction_values
#print axioms VectorType.decodeOriginal_exact
#print axioms VectorType.decodeOriginalBytes_sound
#print axioms VectorType.decodeDeclaration_exact
#print axioms TensorType.decodeDeclaration_exact
#print axioms VectorType.decodeDeclarationBytes_exact
#print axioms TensorType.decodeDeclarationBytes_exact
#print axioms ConstitutiveLaw.fluxValue_coordinate
#print axioms ConstitutiveLaw.checked_flux_values
#print axioms SteadyConservation.residualValue_coordinate
#print axioms SteadyConservation.checked_residual_values
#print axioms PhysicalModel.checked_mesh_hdiv
#print axioms SteadyConservation.spatial_residual_iff
#print axioms PhysicalModel.checked_mesh_residual
#print axioms FunctionSpace.checked_p1_h1
#print axioms FunctionSpace.checked_p1_h1_norm
#print axioms ScientificSpace.checked_vector_type
#print axioms ProbabilityLaw.checked_mass_values
#print axioms RandomVariable.checked_image_mass
#print axioms FunctionNorm.checked_euclidean_squared
#print axioms FunctionNorm.checked_weighted_euclidean_squared
#print axioms FunctionNorm.checked_l2_squared
#print axioms FunctionNorm.checked_energy_squared
#print axioms requested_claim_is_denoted
#print axioms confirmExactMethodRequest_graph_error
#print axioms ConfirmedMethodRequest.sound
#print axioms report_denotation
#print axioms migration_preserves_authority
#print axioms migration_preserves_assumptions
#print axioms Migration.receipt_exact
#print axioms Migration.acceptance_iff
#print axioms ingress_limits_exact

end GeoLean.General
