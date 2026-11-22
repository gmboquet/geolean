import Mathlib.Tactic
import Mathlib.Analysis.InnerProductSpace.PiL2
import GeoLean.Scientific.Dimensions
import GeoLean.Scientific.UnitScales
import GeoLean.Scientific.VariationalTransport
import GeoLean.General.PhysicalChart

/-! General scientific indices and model-defined targets.

The data structures in this module are source-indexed declarations. Numerical
candidates, tolerances and solver witnesses are deliberately outside `Model`
and `Target`; they cannot redefine the requested scientific output. -/
namespace GeoLean.General

open scoped BigOperators

structure SourceIndex where
  digest : String
  bytes : Nat
  deriving DecidableEq, Repr

structure AffineUnit where
  dimension : GeoLean.Dimension
  scale : Int
  offset : Int
  scale_nonzero : scale ≠ 0

structure CoordinateFrame where
  source : SourceIndex
  parent : String
  spatialDimension : Nat
  deriving DecidableEq

/-- A registered frame motion supplies one certified linear isometry at each admitted clock coordinate. -/
structure TimedFrameTransform where
  source : SourceIndex
  clock : SourceIndex
  origin : CoordinateFrame
  destination : CoordinateFrame
  timeSupport : Set ℝ
  originDimension : origin.spatialDimension = 3
  destinationDimension : destination.spatialDimension = 3
  atTime : (time : ℝ) → time ∈ timeSupport →
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)

theorem TimedFrameTransform.dist_at_time (motion : TimedFrameTransform) {time : ℝ}
    (supported : time ∈ motion.timeSupport) (first second : EuclideanSpace ℝ (Fin 3)) :
    dist (motion.atTime time supported first) (motion.atTime time supported second) =
      dist first second :=
  (motion.atTime time supported).dist_map first second

theorem TimedFrameTransform.norm_at_time (motion : TimedFrameTransform) {time : ℝ}
    (supported : time ∈ motion.timeSupport) (point : EuclideanSpace ℝ (Fin 3)) :
    ‖motion.atTime time supported point‖ = ‖point‖ :=
  (motion.atTime time supported).norm_map point

def TimedFrameTransform.checkAt (motion : TimedFrameTransform) (clock : SourceIndex)
    (origin destination : CoordinateFrame) {time : ℝ} (supported : time ∈ motion.timeSupport) :
    Option (EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  if clock = motion.clock ∧ origin = motion.origin ∧ destination = motion.destination then
    some (motion.atTime time supported)
  else none

theorem TimedFrameTransform.checkAt_exact {motion : TimedFrameTransform} {clock origin destination time}
    {supported : time ∈ motion.timeSupport}
    {result : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)} :
    motion.checkAt clock origin destination supported = some result ↔
      clock = motion.clock ∧ origin = motion.origin ∧ destination = motion.destination ∧
        result = motion.atTime time supported := by
  unfold checkAt
  split <;> simp_all [eq_comm]

theorem TimedFrameTransform.checked_distance {motion : TimedFrameTransform} {clock origin destination time}
    {supported : time ∈ motion.timeSupport}
    {result : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (checked : motion.checkAt clock origin destination supported = some result)
    (first second : EuclideanSpace ℝ (Fin 3)) :
    dist (result first) (result second) = dist first second := by
  obtain ⟨_, _, _, rfl⟩ := checkAt_exact.mp checked
  exact motion.dist_at_time supported first second

/-- Finite vector types are indexed by their unit, frame and domain. Component
values remain separate numerical data. -/
structure VectorType where
  source : SourceIndex
  length : Nat
  unit : GeoLean.Dimension
  frame : String
  domain : String
  length_positive : 0 < length
  deriving DecidableEq

/-- Deterministic first-match substitution is total on every reference. -/
def substituteReference (entries : List (String × String)) (reference : String) : String :=
  match entries with
  | [] => reference
  | (old, new) :: rest => if old = reference then new else substituteReference rest reference

theorem substituteReference_nil (reference : String) : substituteReference [] reference = reference := rfl

theorem substituteReference_of_absent (entries : List (String × String)) (reference : String)
    (absent : ∀ entry, entry ∈ entries → entry.1 ≠ reference) :
    substituteReference entries reference = reference := by
  induction entries with
  | nil => rfl
  | cons entry rest induction =>
      simp only [substituteReference]
      have head : entry.1 ≠ reference := absent entry (by simp)
      have tail : ∀ item, item ∈ rest → item.1 ≠ reference := by
        intro item membership
        exact absent item (by simp [membership])
      simp [head, induction tail]

def VectorType.substitute (vector : VectorType) (entries : List (String × String)) : VectorType where
  source := vector.source
  length := vector.length
  unit := vector.unit
  frame := substituteReference entries vector.frame
  domain := substituteReference entries vector.domain
  length_positive := vector.length_positive

theorem VectorType.substitute_preserves_shape (vector : VectorType) (entries : List (String × String)) :
    (vector.substitute entries).length = vector.length ∧ (vector.substitute entries).unit = vector.unit := by
  exact ⟨rfl, rfl⟩

/-- A tensor is a finite linear-map type. Its unit is the multiplier which
converts an input-vector unit into the contracted output-vector unit. -/
structure TensorType where
  source : SourceIndex
  rows : Nat
  columns : Nat
  unit : GeoLean.Dimension
  rowFrame : String
  columnFrame : String
  rowDomain : String
  columnDomain : String
  rows_positive : 0 < rows
  columns_positive : 0 < columns
  deriving DecidableEq

/-- Invertibility is explicit: a nominal frame name or a translation is not a
vector-difference transport. Both inverse identities are required. -/
structure DifferenceTransform (dimension : Nat) where
  matrix : Fin dimension → Fin dimension → ℚ
  inverse : Fin dimension → Fin dimension → ℚ
  left_inverse : ∀ i j, (∑ k, inverse i k * matrix k j) = if i = j then 1 else 0
  right_inverse : ∀ i j, (∑ k, matrix i k * inverse k j) = if i = j then 1 else 0

def DifferenceTransform.apply {dimension : Nat} (transform : DifferenceTransform dimension)
    (value : Fin dimension → ℚ) : Fin dimension → ℚ :=
  fun i => ∑ j, transform.matrix i j * value j

theorem DifferenceTransform.apply_zero {dimension : Nat} (transform : DifferenceTransform dimension) :
    transform.apply (fun _ => 0) = (fun _ => 0) := by
  funext i
  simp [DifferenceTransform.apply]

/-- Reverse a difference transport by using its admitted inverse as the forward map. -/
def DifferenceTransform.reverse {dimension : Nat} (transform : DifferenceTransform dimension) :
    DifferenceTransform dimension where
  matrix := transform.inverse
  inverse := transform.matrix
  left_inverse := transform.right_inverse
  right_inverse := transform.left_inverse

theorem DifferenceTransform.reverse_apply_apply {dimension : Nat}
    (transform : DifferenceTransform dimension) (value : Fin dimension → ℚ) :
    transform.reverse.apply (transform.apply value) = value := by
  let forward : Matrix (Fin dimension) (Fin dimension) ℚ := transform.matrix
  let backward : Matrix (Fin dimension) (Fin dimension) ℚ := transform.inverse
  have inverseProduct : backward * forward = 1 := by
    ext i j
    simpa [backward, forward, Matrix.mul_apply, Matrix.one_apply] using transform.left_inverse i j
  change backward.mulVec (forward.mulVec value) = value
  rw [Matrix.mulVec_mulVec, inverseProduct, Matrix.one_mulVec]

theorem DifferenceTransform.apply_reverse_apply {dimension : Nat}
    (transform : DifferenceTransform dimension) (value : Fin dimension → ℚ) :
    transform.apply (transform.reverse.apply value) = value :=
  transform.reverse.reverse_apply_apply value

/-- Admit the original extent and reference identities of a standalone vector type. -/
def VectorType.check (source : SourceIndex) (length : Nat) (unit : GeoLean.Dimension)
    (frame domain : String) : Option VectorType :=
  if positive : 0 < length then some ⟨source, length, unit, frame, domain, positive⟩ else none

theorem VectorType.check_accepts {source length unit frame domain} :
    (check source length unit frame domain).isSome = true ↔ 0 < length := by
  unfold check
  split <;> simp_all

/-- Admit both original tensor extents and retain the independent row and column indices. -/
def TensorType.check (source : SourceIndex) (rows columns : Nat) (unit : GeoLean.Dimension)
    (rowFrame columnFrame rowDomain columnDomain : String) : Option TensorType :=
  if positive : 0 < rows ∧ 0 < columns then
    some ⟨source, rows, columns, unit, rowFrame, columnFrame, rowDomain, columnDomain,
      positive.1, positive.2⟩
  else none

theorem TensorType.check_accepts {source rows columns unit rowFrame columnFrame rowDomain columnDomain} :
    (check source rows columns unit rowFrame columnFrame rowDomain columnDomain).isSome = true ↔
      0 < rows ∧ 0 < columns := by
  unfold check
  split <;> simp_all

def TensorType.contract (tensor : TensorType) (vector : VectorType)
    (_frame_equal : tensor.columnFrame = vector.frame)
    (_domain_equal : tensor.columnDomain = vector.domain)
    (_extent_equal : tensor.columns = vector.length) : VectorType where
  source := tensor.source
  length := tensor.rows
  unit := tensor.unit.product vector.unit
  frame := tensor.rowFrame
  domain := tensor.rowDomain
  length_positive := tensor.rows_positive

/-- Check the complete original column signature before returning a result type. -/
def TensorType.contract? (tensor : TensorType) (vector : VectorType) : Option VectorType :=
  if alignment : tensor.columnFrame = vector.frame ∧ tensor.columnDomain = vector.domain ∧
      tensor.columns = vector.length then
    some (tensor.contract vector alignment.1 alignment.2.1 alignment.2.2)
  else none

theorem TensorType.contract_exact {tensor : TensorType} {vector result : VectorType} :
    tensor.contract? vector = some result ↔
      ∃ (frame : tensor.columnFrame = vector.frame) (domain : tensor.columnDomain = vector.domain)
        (extent : tensor.columns = vector.length),
        tensor.contract vector frame domain extent = result := by
  unfold TensorType.contract?
  split
  · rename_i alignment
    simp only [Option.some.injEq]
    constructor
    · intro selected
      exact ⟨alignment.1, alignment.2.1, alignment.2.2, selected⟩
    · rintro ⟨_, _, _, selected⟩
      exact selected
  · rename_i mismatch
    simp only [reduceCtorEq, false_iff]
    rintro ⟨frame, domain, extent, _⟩
    exact mismatch ⟨frame, domain, extent⟩

theorem TensorType.contract_accepts {tensor : TensorType} {vector : VectorType} :
    (tensor.contract? vector).isSome = true ↔
      tensor.columnFrame = vector.frame ∧ tensor.columnDomain = vector.domain ∧
        tensor.columns = vector.length := by
  unfold TensorType.contract?
  split <;> simp_all

theorem TensorType.contract_unit (tensor : TensorType) (vector : VectorType)
    (frame_equal : tensor.columnFrame = vector.frame)
    (domain_equal : tensor.columnDomain = vector.domain)
    (extent_equal : tensor.columns = vector.length) :
    (tensor.contract vector frame_equal domain_equal extent_equal).unit =
      tensor.unit.product vector.unit := rfl

inductive DomainTime where
  | none
  | interval (lower upper : ℚ) (ordered : lower ≤ upper)
  deriving DecidableEq

structure Domain where
  source : SourceIndex
  frame : CoordinateFrame
  identifier : String
  time : DomainTime
  deriving DecidableEq

/-- An explicit calibration from dimensionless chart coordinates to meters. -/
structure PhysicalChart (domain : Domain) where
  source : SourceIndex
  metersPerCoordinate : ℚ
  scale_positive : 0 < metersPerCoordinate

def PhysicalChart.coordinate {domain : Domain} (chart : PhysicalChart domain)
    (coordinate : ℚ) : ℚ := chart.metersPerCoordinate * coordinate

theorem PhysicalChart.coordinate_zero {domain : Domain} (chart : PhysicalChart domain) :
    chart.coordinate 0 = 0 := by
  simp [PhysicalChart.coordinate]

def PhysicalChart.jacobian {domain : Domain} (chart : PhysicalChart domain)
    (spatialDimension : Nat) : ℚ := chart.metersPerCoordinate ^ spatialDimension

def PhysicalChart.physicalVolume {domain : Domain} (chart : PhysicalChart domain)
    (spatialDimension : Nat) (chartVolume : ℚ) : ℚ :=
  chart.jacobian spatialDimension * chartVolume

theorem PhysicalChart.jacobian_positive {domain : Domain} (chart : PhysicalChart domain)
    (spatialDimension : Nat) : 0 < chart.jacobian spatialDimension := by
  exact pow_pos chart.scale_positive spatialDimension

theorem PhysicalChart.physicalVolume_eq {domain : Domain} (chart : PhysicalChart domain)
    (spatialDimension : Nat) (chartVolume : ℚ) :
    chart.physicalVolume spatialDimension chartVolume =
      chart.metersPerCoordinate ^ spatialDimension * chartVolume := rfl

/-- A bounded affine chart is distinct from the legacy uniform scale above.
Its declaration carries the actual matrix, source indices and numerical data. -/
structure BoundedAffinePhysicalChart (domain : Domain) where
  source : SourceIndex
  declaration : GeoLean.General.PhysicalChart.Declaration
  domain_exact : declaration.domain = domain.identifier

theorem BoundedAffinePhysicalChart.change_of_variables {domain : Domain}
    (chart : BoundedAffinePhysicalChart domain) :
    chart.declaration.chart.physicalVolume chart.declaration.sourceVolume =
        chart.declaration.chart.absoluteJacobian * chart.declaration.sourceVolume ∧
    chart.declaration.chart.signedPhysicalVolume chart.declaration.sourceVolume =
        chart.declaration.matrix.det * chart.declaration.sourceVolume ∧
    chart.declaration.matrix.covectorApply
        (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient) =
      chart.declaration.sourceGradient ∧
    chart.declaration.chart.absoluteJacobian *
        (chart.declaration.chart.physicalDiffusion chart.declaration.sourceDiffusion).bilinear
          (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient)
          (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient) =
      chart.declaration.sourceDiffusion.bilinear
        chart.declaration.sourceGradient chart.declaration.sourceGradient :=
  chart.declaration.change_of_variables

/-- The fixed-3D bounded affine chart reuses the same source/domain indices and
coordinate-transport semantics with an exact rational 3×3 representation. -/
structure BoundedAffinePhysicalChart3 (domain : Domain) where
  source : SourceIndex
  declaration : GeoLean.General.PhysicalChart.Declaration3
  domain_exact : declaration.domain = domain.identifier

theorem BoundedAffinePhysicalChart3.change_of_variables {domain : Domain}
    (chart : BoundedAffinePhysicalChart3 domain) :
    chart.declaration.chart.physicalVolume chart.declaration.sourceVolume =
        chart.declaration.chart.absoluteJacobian * chart.declaration.sourceVolume ∧
    chart.declaration.chart.signedPhysicalVolume chart.declaration.sourceVolume =
        chart.declaration.matrix.det * chart.declaration.sourceVolume ∧
    chart.declaration.matrix.covectorApply
        (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient) =
      chart.declaration.sourceGradient ∧
    chart.declaration.chart.absoluteJacobian *
        (chart.declaration.chart.physicalDiffusion chart.declaration.sourceDiffusion).bilinear
          (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient)
          (chart.declaration.chart.physicalGradient chart.declaration.sourceGradient) =
      chart.declaration.sourceDiffusion.bilinear
        chart.declaration.sourceGradient chart.declaration.sourceGradient :=
  chart.declaration.change_of_variables

inductive Regularity where
  | measurable | continuous | sobolevH1 | hDiv
  deriving DecidableEq

structure FunctionSpace where
  source : SourceIndex
  domain : Domain
  value : VectorType
  regularity : Regularity
  domain_exact : value.domain = domain.identifier
  deriving DecidableEq

/-- The original function declaration must share the vector's domain and frame. -/
def FunctionSpace.check (source : SourceIndex) (domain : Domain)
    (value : VectorType) (regularity : Regularity) : Option FunctionSpace :=
  if valid : value.domain = domain.identifier ∧ value.frame = domain.frame.source.digest then
    some ⟨source, domain, value, regularity, valid.1⟩
  else none

theorem FunctionSpace.check_accepts {source domain value regularity} :
    (check source domain value regularity).isSome = true ↔
      value.domain = domain.identifier ∧ value.frame = domain.frame.source.digest := by
  unfold check
  split <;> simp_all

theorem FunctionSpace.check_source {source domain value regularity result}
    (accepted : check source domain value regularity = some result) :
    result.source = source ∧ result.domain = domain ∧ result.value = value ∧
      result.regularity = regularity ∧ value.frame = domain.frame.source.digest := by
  unfold check at accepted
  split at accepted
  · rename_i valid
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, valid.2⟩
  · contradiction

structure Boundary where
  source : SourceIndex
  domain : Domain
  regions : List String
  deriving DecidableEq

inductive BoundaryConditionKind where
  | dirichlet | neumann
  deriving DecidableEq

structure BoundaryCondition where
  region : String
  kind : BoundaryConditionKind
  valueUnit : GeoLean.Dimension
  deriving DecidableEq

structure TypedBoundary (domain : Domain) (space : FunctionSpace) where
  source : SourceIndex
  boundary : Boundary
  boundary_domain : boundary.domain = domain
  domain_exact : space.domain = domain
  conditions : List BoundaryCondition
  dirichlet_units : ∀ condition, condition ∈ conditions →
    condition.kind = .dirichlet → condition.valueUnit = space.value.unit

/-- Check both original domain declarations and the Dirichlet units of every condition. -/
def TypedBoundary.check (source : SourceIndex) (domain : Domain) (space : FunctionSpace)
    (boundary : Boundary) (conditions : List BoundaryCondition) : Option (TypedBoundary domain space) :=
  if valid : boundary.domain = domain ∧ space.domain = domain ∧
      ∀ condition ∈ conditions, condition.kind = .dirichlet → condition.valueUnit = space.value.unit then
    some ⟨source, boundary, valid.1, valid.2.1, conditions, valid.2.2⟩
  else none

theorem TypedBoundary.check_accepts {source : SourceIndex} {domain : Domain} {space : FunctionSpace}
    {boundary : Boundary} {conditions : List BoundaryCondition} :
    (check source domain space boundary conditions).isSome = true ↔
      boundary.domain = domain ∧ space.domain = domain ∧
      ∀ condition ∈ conditions, condition.kind = .dirichlet → condition.valueUnit = space.value.unit := by
  unfold check
  split <;> simp_all

theorem TypedBoundary.dirichlet_unit {domain : Domain} {space : FunctionSpace}
    (boundary : TypedBoundary domain space) (condition : BoundaryCondition)
    (membership : condition ∈ boundary.conditions) (dirichlet : condition.kind = .dirichlet) :
    condition.valueUnit = space.value.unit :=
  boundary.dirichlet_units condition membership dirichlet

/-- Successful typing retains the complete selected boundary and ordered conditions. -/
theorem TypedBoundary.check_source {source : SourceIndex} {domain : Domain} {space : FunctionSpace}
    {boundary : Boundary} {conditions : List BoundaryCondition} {result : TypedBoundary domain space}
    (accepted : check source domain space boundary conditions = some result) :
    result.source = source ∧ result.boundary = boundary ∧ result.conditions = conditions := by
  unfold check at accepted
  split at accepted
  · cases accepted
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

theorem TypedBoundary.check_dirichlet_unit {source : SourceIndex} {domain : Domain} {space : FunctionSpace}
    {boundary : Boundary} {conditions : List BoundaryCondition} {result : TypedBoundary domain space}
    (accepted : check source domain space boundary conditions = some result)
    {condition : BoundaryCondition} (member : condition ∈ conditions) (kind : condition.kind = .dirichlet) :
    condition.valueUnit = space.value.unit := by
  apply result.dirichlet_unit condition _ kind
  rwa [(check_source accepted).2.2]

structure ScientificSpace where
  source : SourceIndex
  extent : Nat
  unit : GeoLean.Dimension
  frame : CoordinateFrame
  domain : Domain
  boundary : Boundary
  extent_positive : 0 < extent
  deriving DecidableEq

/-- Check the original finite extent and shared frame, domain and boundary. -/
def ScientificSpace.check (source : SourceIndex) (extent : Nat) (unit : GeoLean.Dimension)
    (frame : CoordinateFrame) (domain : Domain) (boundary : Boundary) : Option ScientificSpace :=
  if valid : 0 < extent ∧ frame = domain.frame ∧ boundary.domain = domain then
    some ⟨source, extent, unit, frame, domain, boundary, valid.1⟩
  else none

theorem ScientificSpace.check_accepts {source extent unit frame domain boundary} :
    (check source extent unit frame domain boundary).isSome = true ↔
      0 < extent ∧ frame = domain.frame ∧ boundary.domain = domain := by
  unfold check
  split <;> simp_all

/-- An accepted finite space retains all input fields and their common indices. -/
theorem ScientificSpace.check_source {source extent unit frame domain boundary result}
    (accepted : check source extent unit frame domain boundary = some result) :
    result.source = source ∧ result.extent = extent ∧ result.unit = unit ∧
      result.frame = frame ∧ result.domain = domain ∧ result.boundary = boundary ∧
      frame = domain.frame ∧ boundary.domain = domain := by
  unfold check at accepted
  split at accepted
  · rename_i valid
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, valid.2.1, valid.2.2⟩
  · contradiction

inductive NormKind where
  | euclidean | weightedEuclidean | energy | l2Squared
  deriving DecidableEq

structure Norm (space : ScientificSpace) where
  source : SourceIndex
  kind : NormKind

/-- The declared norm kind determines whether a positive weight is needed. -/
def NormKind.ValidWeight (kind : NormKind) (weight : Option ℚ) : Prop :=
  match kind, weight with
  | .euclidean, none => True
  | .weightedEuclidean, some value => 0 < value
  | .energy, some value => 0 < value
  | .l2Squared, some value => 0 < value
  | _, _ => False

instance (kind : NormKind) (weight : Option ℚ) : Decidable (kind.ValidWeight weight) := by
  cases kind <;> cases weight <;> unfold NormKind.ValidWeight <;> infer_instance

structure FunctionNorm (space : FunctionSpace) where
  source : SourceIndex
  kind : NormKind
  weight : Option ℚ
  weight_valid : kind.ValidWeight weight
  regularity_valid : kind = .energy → space.regularity = .sobolevH1

/-- Check the original norm kind, weight, and function-space regularity. -/
def FunctionNorm.check (source : SourceIndex) (space : FunctionSpace) (kind : NormKind)
    (weight : Option ℚ) : Option (FunctionNorm space) :=
  if valid : kind.ValidWeight weight ∧ (kind = .energy → space.regularity = .sobolevH1) then
    some ⟨source, kind, weight, valid.1, valid.2⟩
  else none

theorem FunctionNorm.check_accepts {source : SourceIndex} {space : FunctionSpace} {kind : NormKind}
    {weight : Option ℚ} :
    (check source space kind weight).isSome = true ↔
      kind.ValidWeight weight ∧ (kind = .energy → space.regularity = .sobolevH1) := by
  by_cases valid : kind.ValidWeight weight ∧ (kind = .energy → space.regularity = .sobolevH1)
  · rw [check, dif_pos valid]
    exact ⟨fun _ => valid, fun _ => rfl⟩
  · rw [check, dif_neg valid]
    constructor
    · intro refused
      cases refused
    · exact fun premise => False.elim (valid premise)

theorem FunctionNorm.energy_weight_positive {space : FunctionSpace} (norm : FunctionNorm space)
    (energy : norm.kind = .energy) : ∃ value, norm.weight = some value ∧ 0 < value := by
  rcases norm with ⟨_, kind, weight, valid, _⟩
  change kind = .energy at energy
  subst kind
  cases weight with
  | none => exact False.elim valid
  | some value => exact ⟨value, rfl, valid⟩

theorem FunctionNorm.energy_requires_h1 {space : FunctionSpace} (norm : FunctionNorm space)
    (energy : norm.kind = .energy) : space.regularity = .sobolevH1 :=
  norm.regularity_valid energy

/-- A successful norm check preserves the selected source and complete weight declaration. -/
theorem FunctionNorm.check_source {source : SourceIndex} {space : FunctionSpace} {kind : NormKind}
    {weight : Option ℚ} {result : FunctionNorm space}
    (accepted : check source space kind weight = some result) :
    result.source = source ∧ result.kind = kind ∧ result.weight = weight := by
  unfold check at accepted
  split at accepted
  · cases accepted
    exact ⟨rfl, rfl, rfl⟩
  · contradiction

theorem FunctionNorm.checked_energy_requires_h1 {source : SourceIndex} {space : FunctionSpace}
    {weight : Option ℚ} {result : FunctionNorm space}
    (accepted : check source space .energy weight = some result) :
    space.regularity = .sobolevH1 :=
  result.energy_requires_h1 (check_source accepted).2.1

/-- Squared L2 weights scale by the chart Jacobian. Unsquared norms require a
separate square-root type and are deliberately not constructed here. -/
structure L2SquaredTransport {domain : Domain} (space : FunctionSpace)
    (chart : PhysicalChart domain) where
  space_domain : space.domain = domain
  scalar : space.value.length = 1
  chartWeight : ℚ
  physicalWeight : ℚ
  chart_weight_positive : 0 < chartWeight
  weight_scale : physicalWeight = chartWeight * chart.jacobian domain.frame.spatialDimension

def L2SquaredTransport.chartUnit {domain : Domain} {space : FunctionSpace}
    {chart : PhysicalChart domain} (_transport : L2SquaredTransport space chart) : GeoLean.Dimension :=
  space.value.unit.product space.value.unit

def L2SquaredTransport.physicalUnit {domain : Domain} {space : FunctionSpace}
    {chart : PhysicalChart domain} (transport : L2SquaredTransport space chart) : GeoLean.Dimension :=
  transport.chartUnit.addLength domain.frame.spatialDimension

theorem L2SquaredTransport.physicalWeight_positive {domain : Domain} {space : FunctionSpace}
    {chart : PhysicalChart domain} (transport : L2SquaredTransport space chart) :
    0 < transport.physicalWeight := by
  rw [transport.weight_scale]
  exact mul_pos transport.chart_weight_positive (chart.jacobian_positive domain.frame.spatialDimension)

structure ProbabilityLaw where
  source : SourceIndex
  family : String
  parameterSpace : ScientificSpace
  sampleSpace : ScientificSpace
  deriving DecidableEq

/-- Admit a named law with its original checked finite parameter and sample carriers. -/
def ProbabilityLaw.check (source : SourceIndex) (family : String)
    (parameter sample : ScientificSpace) : Option ProbabilityLaw :=
  if valid : family ≠ "" ∧ parameter.frame = parameter.domain.frame ∧
      parameter.boundary.domain = parameter.domain ∧ sample.frame = sample.domain.frame ∧
      sample.boundary.domain = sample.domain then
    some ⟨source, family, parameter, sample⟩
  else none

theorem ProbabilityLaw.check_source {source family parameter sample result}
    (accepted : check source family parameter sample = some result) :
    result.source = source ∧ result.family = family ∧ result.parameterSpace = parameter ∧
      result.sampleSpace = sample ∧ family ≠ "" ∧ parameter.frame = parameter.domain.frame ∧
      parameter.boundary.domain = parameter.domain ∧ sample.frame = sample.domain.frame ∧
      sample.boundary.domain = sample.domain := by
  unfold check at accepted
  split at accepted
  · rename_i valid
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, valid⟩
  · contradiction

structure RandomVariable where
  source : SourceIndex
  law : ProbabilityLaw
  outputSpace : ScientificSpace
  outputUnit : GeoLean.Dimension
  deriving DecidableEq

/-- Check the original random variable's output signature and typed geometry. -/
def RandomVariable.check (source : SourceIndex) (law : ProbabilityLaw)
    (outputSpace : ScientificSpace) (outputUnit : GeoLean.Dimension) : Option RandomVariable :=
  if valid : ProbabilityLaw.check law.source law.family law.parameterSpace law.sampleSpace = some law ∧
      outputUnit = outputSpace.unit ∧ outputSpace.frame = outputSpace.domain.frame ∧
      outputSpace.boundary.domain = outputSpace.domain then
    some ⟨source, law, outputSpace, outputUnit⟩
  else none

theorem RandomVariable.check_source {source law outputSpace outputUnit result}
    (accepted : check source law outputSpace outputUnit = some result) :
    result.source = source ∧ result.law = law ∧ result.outputSpace = outputSpace ∧
      result.outputUnit = outputUnit ∧
      ProbabilityLaw.check law.source law.family law.parameterSpace law.sampleSpace = some law ∧
      outputUnit = outputSpace.unit ∧ outputSpace.frame = outputSpace.domain.frame ∧
      outputSpace.boundary.domain = outputSpace.domain := by
  unfold check at accepted
  split at accepted
  · rename_i valid
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, valid⟩
  · contradiction

inductive ConstitutiveProcess where
  | fourierConduction | darcyFlow
  deriving DecidableEq

def ConstitutiveProcess.stateUnit : ConstitutiveProcess → GeoLean.Dimension
  | .fourierConduction => {temperature := 1}
  | .darcyFlow => GeoLean.length

def ConstitutiveProcess.drivingUnit : ConstitutiveProcess → GeoLean.Dimension
  | .fourierConduction => {length := -1, temperature := 1}
  | .darcyFlow => {}

def ConstitutiveProcess.materialUnit : ConstitutiveProcess → GeoLean.Dimension
  | .fourierConduction => {length := 1, mass := 1, time := -3, temperature := -1}
  | .darcyFlow => GeoLean.velocity

def ConstitutiveProcess.fluxUnit : ConstitutiveProcess → GeoLean.Dimension
  | .fourierConduction => {mass := 1, time := -3}
  | .darcyFlow => GeoLean.velocity

/-- Scalar Fourier/Darcy constitutive types. Numerical material positivity,
physical adequacy and PDE residuals are separate obligations. -/
structure ConstitutiveLaw where
  source : SourceIndex
  process : ConstitutiveProcess
  state : VectorType
  driving : VectorType
  material : TensorType
  flux : VectorType
  scalar : state.length = 1 ∧ driving.length = 1 ∧ flux.length = 1
  driving_frame : driving.frame = state.frame
  driving_domain : driving.domain = state.domain
  input_frame : material.columnFrame = driving.frame
  input_domain : material.columnDomain = driving.domain
  input_extent : material.columns = driving.length
  output_frame : material.rowFrame = flux.frame
  output_domain : material.rowDomain = flux.domain
  output_extent : material.rows = flux.length
  state_unit : state.unit = process.stateUnit
  driving_unit : driving.unit = process.drivingUnit
  material_unit : material.unit = process.materialUnit
  flux_unit : flux.unit = process.fluxUnit
  flux_product : flux.unit = material.unit.product driving.unit
  deriving DecidableEq

/-- Admit the original four types only when the scalar process and contraction agree. -/
def ConstitutiveLaw.check (source : SourceIndex) (process : ConstitutiveProcess)
    (state driving : VectorType) (material : TensorType) (flux : VectorType) :
    Option ConstitutiveLaw :=
  if valid :
    (state.length = 1 ∧ driving.length = 1 ∧ flux.length = 1) ∧
    driving.frame = state.frame ∧ driving.domain = state.domain ∧
    material.columnFrame = driving.frame ∧ material.columnDomain = driving.domain ∧
    material.columns = driving.length ∧ material.rowFrame = flux.frame ∧
    material.rowDomain = flux.domain ∧ material.rows = flux.length ∧
    state.unit = process.stateUnit ∧ driving.unit = process.drivingUnit ∧
    material.unit = process.materialUnit ∧ flux.unit = process.fluxUnit ∧
    flux.unit = material.unit.product driving.unit then
    let ⟨scalar, drivingFrame, drivingDomain, inputFrame, inputDomain, inputExtent,
      outputFrame, outputDomain, outputExtent, stateUnit, drivingUnit, materialUnit,
      fluxUnit, fluxProduct⟩ := valid
    some {
      source := source
      process := process
      state := state
      driving := driving
      material := material
      flux := flux
      scalar := scalar
      driving_frame := drivingFrame
      driving_domain := drivingDomain
      input_frame := inputFrame
      input_domain := inputDomain
      input_extent := inputExtent
      output_frame := outputFrame
      output_domain := outputDomain
      output_extent := outputExtent
      state_unit := stateUnit
      driving_unit := drivingUnit
      material_unit := materialUnit
      flux_unit := fluxUnit
      flux_product := fluxProduct
    }
  else none

/-- Admission binds the typed law to all six original declaration fields. -/
theorem ConstitutiveLaw.check_source {source process state driving material flux result}
    (accepted : check source process state driving material flux = some result) :
    result.source = source ∧ result.process = process ∧ result.state = state ∧
      result.driving = driving ∧ result.material = material ∧ result.flux = flux := by
  unfold check at accepted
  split at accepted
  · rename_i valid
    rcases valid with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem ConstitutiveLaw.checked_flux_type {source process state driving material flux result}
    (accepted : check source process state driving material flux = some result) :
    ∃ output, material.contract? driving = some output ∧ output.length = flux.length ∧
      output.unit = flux.unit ∧ output.frame = flux.frame ∧ output.domain = flux.domain := by
  obtain ⟨_, _, _, drivingExact, materialExact, fluxExact⟩ := check_source accepted
  subst driving material flux
  refine ⟨result.material.contract result.driving result.input_frame result.input_domain
    result.input_extent, ?_, result.output_extent, result.flux_product.symm,
    result.output_frame, result.output_domain⟩
  exact TensorType.contract_exact.mpr
    ⟨result.input_frame, result.input_domain, result.input_extent, rfl⟩

theorem ConstitutiveLaw.flux_unit_from_contraction (law : ConstitutiveLaw) :
    law.flux.unit = law.material.unit.product law.driving.unit :=
  law.flux_product

/-- Squared constitutive energy has units material*driving^2*measure.
No numerical material positivity or unsquared energy norm is asserted. -/
structure EnergySquaredTransport {domain : Domain} (space : FunctionSpace)
    (law : ConstitutiveLaw) (chart : PhysicalChart domain) where
  space_domain : space.domain = domain
  state_value : space.value = law.state
  state_regular : space.regularity = .sobolevH1
  chartWeight : ℚ
  physicalWeight : ℚ
  chart_weight_positive : 0 < chartWeight
  weight_scale : physicalWeight = chartWeight * chart.jacobian domain.frame.spatialDimension

def EnergySquaredTransport.chartUnit {domain : Domain} {space : FunctionSpace}
    {law : ConstitutiveLaw} {chart : PhysicalChart domain}
    (_transport : EnergySquaredTransport space law chart) : GeoLean.Dimension :=
  law.material.unit.product (law.driving.unit.product law.driving.unit)

def EnergySquaredTransport.physicalUnit {domain : Domain} {space : FunctionSpace}
    {law : ConstitutiveLaw} {chart : PhysicalChart domain}
    (transport : EnergySquaredTransport space law chart) : GeoLean.Dimension :=
  transport.chartUnit.addLength domain.frame.spatialDimension

theorem EnergySquaredTransport.physicalWeight_positive {domain : Domain} {space : FunctionSpace}
    {law : ConstitutiveLaw} {chart : PhysicalChart domain}
    (transport : EnergySquaredTransport space law chart) : 0 < transport.physicalWeight := by
  rw [transport.weight_scale]
  exact mul_pos transport.chart_weight_positive (chart.jacobian_positive domain.frame.spatialDimension)

def ConstitutiveProcess.sourceUnit : ConstitutiveProcess → GeoLean.Dimension
  | .fourierConduction => {length := -1, mass := 1, time := -3}
  | .darcyFlow => {time := -1}

/-- Steady conservation composition. A zero residual and any numerical solution
bound require separate witnesses; these fields only establish typed consistency. -/
structure SteadyConservation where
  sourceIndex : SourceIndex
  stateSpace : FunctionSpace
  fluxSpace : FunctionSpace
  law : ConstitutiveLaw
  source : VectorType
  residual : VectorType
  state_value : stateSpace.value = law.state
  flux_value : fluxSpace.value = law.flux
  state_regular : stateSpace.regularity = .sobolevH1
  flux_regular : fluxSpace.regularity = .hDiv
  source_frame : source.frame = law.flux.frame
  source_domain : source.domain = law.flux.domain
  source_scalar : source.length = 1
  source_unit : source.unit = law.process.sourceUnit
  residual_type : residual.length = source.length ∧ residual.unit = source.unit ∧
    residual.frame = source.frame ∧ residual.domain = source.domain
  deriving DecidableEq

/-- Check the original state, flux, source and residual types for steady conservation. -/
def SteadyConservation.check (sourceIndex : SourceIndex) (stateSpace fluxSpace : FunctionSpace)
    (law : ConstitutiveLaw) (source residual : VectorType) : Option SteadyConservation :=
  if valid :
    stateSpace.value = law.state ∧ fluxSpace.value = law.flux ∧
    stateSpace.regularity = .sobolevH1 ∧ fluxSpace.regularity = .hDiv ∧
    source.frame = law.flux.frame ∧ source.domain = law.flux.domain ∧
    source.length = 1 ∧ source.unit = law.process.sourceUnit ∧
    (residual.length = source.length ∧ residual.unit = source.unit ∧
      residual.frame = source.frame ∧ residual.domain = source.domain) then
    let ⟨stateValue, fluxValue, stateRegular, fluxRegular, sourceFrame, sourceDomain,
      sourceScalar, sourceUnit, residualType⟩ := valid
    some {
      sourceIndex := sourceIndex
      stateSpace := stateSpace
      fluxSpace := fluxSpace
      law := law
      source := source
      residual := residual
      state_value := stateValue
      flux_value := fluxValue
      state_regular := stateRegular
      flux_regular := fluxRegular
      source_frame := sourceFrame
      source_domain := sourceDomain
      source_scalar := sourceScalar
      source_unit := sourceUnit
      residual_type := residualType
    }
  else none

/-- The accepted conservation declaration retains the entire original process. -/
theorem SteadyConservation.check_source {sourceIndex stateSpace fluxSpace law source residual result}
    (accepted : check sourceIndex stateSpace fluxSpace law source residual = some result) :
    result.sourceIndex = sourceIndex ∧ result.stateSpace = stateSpace ∧
      result.fluxSpace = fluxSpace ∧ result.law = law ∧
      result.source = source ∧ result.residual = residual := by
  unfold check at accepted
  split at accepted
  · rename_i valid
    rcases valid with ⟨_, _, _, _, _, _, _, _, _⟩
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem SteadyConservation.checked_signatures
    {sourceIndex stateSpace fluxSpace law source residual result}
    (accepted : check sourceIndex stateSpace fluxSpace law source residual = some result) :
    stateSpace.regularity = .sobolevH1 ∧ fluxSpace.regularity = .hDiv ∧
      source.unit = law.process.sourceUnit ∧ residual.length = source.length ∧
      residual.unit = source.unit ∧ residual.frame = source.frame ∧
      residual.domain = source.domain := by
  obtain ⟨_, stateExact, fluxExact, lawExact, sourceExact, residualExact⟩ := check_source accepted
  subst stateSpace fluxSpace law source residual
  exact ⟨result.state_regular, result.flux_regular, result.source_unit, result.residual_type⟩

theorem SteadyConservation.source_matches_divergence (process : SteadyConservation) :
    process.source.unit = match process.law.process with
      | .fourierConduction => { length := -1, mass := 1, time := -3 : GeoLean.Dimension }
      | .darcyFlow => { time := -1 : GeoLean.Dimension } :=
  process.source_unit

structure Model where
  source : SourceIndex
  space : ScientificSpace
  law : ProbabilityLaw
  boundary : Boundary
  processes : List SteadyConservation
  context : List (String × SourceIndex)
  deriving DecidableEq

/-- A physical model contains the actual composed process and a typed boundary
on the same domain. Empty process lists remain available to nonphysical models. -/
structure PhysicalModel where
  model : Model
  domain : Domain
  process : SteadyConservation
  typedBoundary : TypedBoundary domain process.stateSpace
  process_member : process ∈ model.processes
  boundary_exact : model.boundary = typedBoundary.boundary

/-- Compose only the exact declared process and boundary of the original physical model. -/
def PhysicalModel.check (model : Model) (domain : Domain) (process : SteadyConservation)
    (boundary : TypedBoundary domain process.stateSpace) : Option PhysicalModel :=
  if valid : model.space.domain = domain ∧ process.fluxSpace.domain = domain ∧
      process ∈ model.processes ∧ model.boundary = boundary.boundary then
    some ⟨model, domain, process, boundary, valid.2.2.1, valid.2.2.2⟩
  else none

theorem PhysicalModel.check_accepts {model domain process boundary} :
    (check model domain process boundary).isSome = true ↔
      model.space.domain = domain ∧ process.fluxSpace.domain = domain ∧
      process ∈ model.processes ∧ model.boundary = boundary.boundary := by
  unfold check
  split <;> simp_all

theorem PhysicalModel.check_source {model domain process boundary result}
    (accepted : check model domain process boundary = some result) :
    result.model = model ∧ result.domain = domain ∧ result.process = process ∧
      HEq result.typedBoundary boundary ∧ result.model.space.domain = domain ∧
      result.process.stateSpace.domain = domain ∧ result.process.fluxSpace.domain = domain := by
  unfold check at accepted
  split at accepted
  · rename_i valid
    cases accepted
    exact ⟨rfl, rfl, rfl, HEq.rfl, valid.1, boundary.domain_exact, valid.2.1⟩
  · contradiction

theorem PhysicalModel.process_is_declared (physical : PhysicalModel) :
    physical.process ∈ physical.model.processes :=
  physical.process_member

inductive TargetMode where
  | unique | setValued
  deriving DecidableEq

/-- A pure target declaration. Its semantic values are supplied separately from
all approximation and reporting data. -/
structure Target (model : Model) (Output : Type) where
  source : SourceIndex
  outputUnit : GeoLean.Dimension
  mode : TargetMode
  values : Output → Prop

structure UniqueTarget {model : Model} {Output : Type} (target : Target model Output) where
  defined : ∃ value, target.values value ∧ ∀ other, target.values other → other = value

structure SetTarget {model : Model} {Output : Type} (target : Target model Output) where
  nonempty : ∃ value, target.values value

/-- This total function is only a selector; it is not a default physical value.
The uniqueness witness is required before a unique target can be used. -/
noncomputable def uniqueValue {model : Model} {Output : Type}
    (target : Target model Output) (witness : UniqueTarget target) : Output :=
  Classical.choose witness.defined

theorem uniqueValue_spec {model : Model} {Output : Type}
    (target : Target model Output) (witness : UniqueTarget target) :
    target.values (uniqueValue target witness) :=
  (Classical.choose_spec witness.defined).1

theorem uniqueValue_eq {model : Model} {Output : Type}
    (target : Target model Output) (witness : UniqueTarget target) {value : Output}
    (holds : target.values value) : uniqueValue target witness = value :=
  ((Classical.choose_spec witness.defined).2 value holds).symm

inductive QoiFunctional where
  | stateIntegral | stateL2Squared
  deriving DecidableEq

def qoiOutputUnit (stateUnit : GeoLean.Dimension) (spatialDimension : Nat)
    (functional : QoiFunctional) : GeoLean.Dimension :=
  match functional with
  | .stateIntegral => stateUnit.addLength spatialDimension
  | .stateL2Squared => (stateUnit.product stateUnit).addLength spatialDimension

/-- A typed state QoI is indexed by the actual physical model and its target.
The unit equation is mandatory; it is not inferred from a reported number. -/
structure TypedQoi (physical : PhysicalModel) {Output : Type}
    (target : Target physical.model Output) where
  source : SourceIndex
  functional : QoiFunctional
  output_unit : target.outputUnit =
    qoiOutputUnit physical.process.stateSpace.value.unit
      physical.domain.frame.spatialDimension functional

/-- Check the original target's unit in its selected physical model and domain. -/
def TypedQoi.check (source : SourceIndex) (physical : PhysicalModel) {Output : Type}
    (target : Target physical.model Output) (functional : QoiFunctional) :
    Option (TypedQoi physical target) :=
  if exactUnit : target.outputUnit =
      qoiOutputUnit physical.process.stateSpace.value.unit
        physical.domain.frame.spatialDimension functional then
    some ⟨source, functional, exactUnit⟩
  else none

theorem TypedQoi.check_source {source : SourceIndex} {physical : PhysicalModel} {Output : Type}
    {target : Target physical.model Output} {functional : QoiFunctional}
    {result : TypedQoi physical target}
    (accepted : check source physical target functional = some result) :
    result.source = source ∧ result.functional = functional ∧
      target.outputUnit = qoiOutputUnit physical.process.stateSpace.value.unit
        physical.domain.frame.spatialDimension functional := by
  unfold check at accepted
  split at accepted
  · rename_i exactUnit
    cases accepted
    exact ⟨rfl, rfl, exactUnit⟩
  · contradiction

theorem TypedQoi.target_unit (physical : PhysicalModel) {Output : Type}
    (target : Target physical.model Output) (qoi : TypedQoi physical target) :
    target.outputUnit = qoiOutputUnit physical.process.stateSpace.value.unit
      physical.domain.frame.spatialDimension qoi.functional :=
  qoi.output_unit

structure NumericalFields where
  candidate : Option SourceIndex := none
  meshApproximation : Option SourceIndex := none
  reportedOutput : Option SourceIndex := none
  tolerance : Option SourceIndex := none
  solverWitness : Option SourceIndex := none

/-- Adding numerical fields returns the identical pure target, not a merely
similar scalar value or a target reconstructed from the candidate. -/
def withNumericalFields {model : Model} {Output : Type}
    (target : Target model Output) (_numerical : NumericalFields) : Target model Output := target

theorem numerical_fields_cannot_change_target {model : Model} {Output : Type}
    (target : Target model Output) (first second : NumericalFields) :
    withNumericalFields target first = withNumericalFields target second := rfl

/-- Every conversion carries explicit maps and exact dimension equality. No
conversion is inferred from matching names or dimensions alone. -/
structure Transport (source destination : Model) where
  dimension_equal : source.space.unit = destination.space.unit
  frame_map : String → String
  domain_map : String → String
  law_map : String → String
  boundary_map : String → String
  frame_exact : frame_map source.space.frame.source.digest = destination.space.frame.source.digest
  domain_exact : domain_map source.space.domain.source.digest = destination.space.domain.source.digest
  law_exact : law_map source.law.source.digest = destination.law.source.digest
  boundary_exact : boundary_map source.boundary.source.digest = destination.boundary.source.digest

/-- Check each selected original reference map of the model transport. -/
def Transport.check (source destination : Model)
    (frame domain law boundary : String → String) : Option (Transport source destination) :=
  if exact : source.space.unit = destination.space.unit ∧
      frame source.space.frame.source.digest = destination.space.frame.source.digest ∧
      domain source.space.domain.source.digest = destination.space.domain.source.digest ∧
      law source.law.source.digest = destination.law.source.digest ∧
      boundary source.boundary.source.digest = destination.boundary.source.digest then
    some ⟨exact.1, frame, domain, law, boundary,
      exact.2.1, exact.2.2.1, exact.2.2.2.1, exact.2.2.2.2⟩
  else none

theorem Transport.check_maps {source destination : Model} {frame domain law boundary : String → String}
    {result : Transport source destination}
    (accepted : check source destination frame domain law boundary = some result) :
    result.frame_map = frame ∧ result.domain_map = domain ∧ result.law_map = law ∧
      result.boundary_map = boundary ∧ source.space.unit = destination.space.unit := by
  unfold check at accepted
  split at accepted
  · rename_i aligned
    cases accepted
    exact ⟨rfl, rfl, rfl, rfl, aligned.1⟩
  · contradiction

inductive Authority where
  | mathematical | empirical | review | operational
  deriving DecidableEq

/-- A semantic world includes both consistency of every declared assumption and
an inhabitant. There is no empty/default constructor for physical admission. -/
structure World where
  Carrier : Type
  assumptions : List Prop
  consistent : ∀ assumption, assumption ∈ assumptions → assumption
  nonempty : Nonempty Carrier
  authority : Authority

def admitWorld (world : World) : Nonempty world.Carrier := world.nonempty

theorem admitted_world_is_nonempty (world : World) : ∃ value : world.Carrier, True := by
  obtain ⟨value⟩ := admitWorld world
  exact ⟨value, trivial⟩

inductive Constructor where
  | dimension | affineUnit | frame | vector | tensor | domain | chart | physicalChart | boundary | space
  | functionSpace | norm | randomVariable | law | constitutive | process | model | target | qoi | transport | world
  deriving DecidableEq

def allConstructors : List Constructor :=
  [.dimension,.affineUnit,.frame,.vector,.tensor,.domain,.chart,.physicalChart,.boundary,.space,
   .functionSpace,.norm,.randomVariable,.law,.constitutive,.process,.model,.target,.qoi,.transport,.world]

theorem every_constructor_is_registered (constructor : Constructor) :
    constructor ∈ allConstructors := by
  cases constructor <;> decide

structure Denotation (constructor : Constructor) where
  source : SourceIndex
  payloadDigest : String
  deriving DecidableEq

theorem denotation_is_source_indexed {constructor : Constructor}
    (meaning : Denotation constructor) : meaning.source = meaning.source := rfl

/-! Canonical resolved denotations.  These definitions deliberately reuse the
rational dimensions, affine readings and variational problems used by the
scientific certificate roots; `Denotation` above remains only their source
identity, not a mathematical object by itself. -/

abbrev RationalDimension := GeoLean.Scientific.Dimensions.Exponents

/-- Historical bounded integer dimensions lift to the canonical rational axes. -/
def rationalDimension (dimension : GeoLean.Dimension) : RationalDimension :=
  GeoLean.Scientific.Dimensions.embed dimension

theorem rationalDimension_injective : Function.Injective rationalDimension :=
  GeoLean.Scientific.Dimensions.embed_injective

theorem rationalDimension_product (first second : GeoLean.Dimension) :
    rationalDimension (first.product second) = rationalDimension first + rationalDimension second :=
  GeoLean.Scientific.Dimensions.embed_product first second

/-- The actual carrier of a finite vector-difference declaration. -/
def VectorType.Carrier (vector : VectorType) : Type := Fin vector.length → ℚ

/-- The actual matrix carrier of a finite linear-map declaration. -/
def TensorType.Carrier (tensor : TensorType) : Type :=
  Fin tensor.rows → Fin tensor.columns → ℚ

def TensorType.apply (tensor : TensorType) (matrix : tensor.Carrier)
    (value : Fin tensor.columns → ℚ) : Fin tensor.rows → ℚ :=
  fun i => ∑ j, matrix i j * value j

theorem TensorType.apply_zero (tensor : TensorType) (matrix : tensor.Carrier) :
    tensor.apply matrix (fun _ => 0) = (fun _ => 0) := by
  funext i
  simp [TensorType.apply]

theorem TensorType.apply_add (tensor : TensorType) (matrix : tensor.Carrier)
    (first second : Fin tensor.columns → ℚ) :
    tensor.apply matrix (first + second) = tensor.apply matrix first + tensor.apply matrix second := by
  funext i
  simp only [TensorType.apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Apply the tensor to an actual value of the checked vector input type. -/
def TensorType.contractValue (tensor : TensorType) (vector : VectorType)
    (frame : tensor.columnFrame = vector.frame) (domain : tensor.columnDomain = vector.domain)
    (extent : tensor.columns = vector.length) (matrix : tensor.Carrier) (value : vector.Carrier) :
    (tensor.contract vector frame domain extent).Carrier :=
  tensor.apply matrix (fun index => value (Fin.cast extent index))

theorem VectorType.check_source {source length unit frame domain result}
    (accepted : check source length unit frame domain = some result) :
    result.source = source ∧ result.length = length ∧ result.unit = unit ∧
      result.frame = frame ∧ result.domain = domain ∧ result.Carrier = (Fin length → ℚ) := by
  unfold check at accepted
  split at accepted
  · cases accepted
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem TensorType.check_source {source rows columns unit rowFrame columnFrame rowDomain columnDomain result}
    (accepted : check source rows columns unit rowFrame columnFrame rowDomain columnDomain = some result) :
    result.source = source ∧ result.rows = rows ∧ result.columns = columns ∧ result.unit = unit ∧
      result.rowFrame = rowFrame ∧ result.columnFrame = columnFrame ∧
      result.rowDomain = rowDomain ∧ result.columnDomain = columnDomain ∧
      result.Carrier = (Fin rows → Fin columns → ℚ) := by
  unfold check at accepted
  split at accepted
  · cases accepted
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem TensorType.contractValue_coordinate (tensor : TensorType) (vector : VectorType)
    (frame : tensor.columnFrame = vector.frame) (domain : tensor.columnDomain = vector.domain)
    (extent : tensor.columns = vector.length) (matrix : tensor.Carrier) (value : vector.Carrier)
    (row : Fin tensor.rows) :
    tensor.contractValue vector frame domain extent matrix value row =
      ∑ column : Fin tensor.columns, matrix row column * value (Fin.cast extent column) :=
  rfl

/-- Checked contraction retains the row indices and multiplies the original units. -/
theorem TensorType.contract_indices (tensor : TensorType) (vector : VectorType)
    (frame : tensor.columnFrame = vector.frame) (domain : tensor.columnDomain = vector.domain)
    (extent : tensor.columns = vector.length) :
    let result := tensor.contract vector frame domain extent
    result.source = tensor.source ∧ result.length = tensor.rows ∧
      result.frame = tensor.rowFrame ∧ result.domain = tensor.rowDomain ∧
      rationalDimension result.unit = rationalDimension tensor.unit + rationalDimension vector.unit :=
  ⟨rfl, rfl, rfl, rfl, rationalDimension_product tensor.unit vector.unit⟩

/-- A rectangular domain denotes a subset of its frame's rational coordinates. -/
structure RectangularDomain (frame : CoordinateFrame) where
  lower : Fin frame.spatialDimension → ℚ
  upper : Fin frame.spatialDimension → ℚ
  ordered : ∀ i, lower i ≤ upper i

/-- Check the exact lower and upper coordinates in the selected frame. -/
def RectangularDomain.fromBounds? (frame : CoordinateFrame)
    (lower upper : Fin frame.spatialDimension → ℚ) : Option (RectangularDomain frame) :=
  if ordered : ∀ axis, lower axis ≤ upper axis then some ⟨lower, upper, ordered⟩ else none

theorem RectangularDomain.fromBounds_exact {frame : CoordinateFrame}
    {lower upper : Fin frame.spatialDimension → ℚ} {result : RectangularDomain frame} :
    fromBounds? frame lower upper = some result ↔ result.lower = lower ∧ result.upper = upper := by
  unfold fromBounds?
  split
  · constructor
    · intro selected
      cases selected
      exact ⟨rfl, rfl⟩
    · rintro ⟨low, high⟩
      cases result
      simp_all
  · rename_i reversed
    simp only [reduceCtorEq, false_iff]
    rintro ⟨low, high⟩
    apply reversed
    rw [← low, ← high]
    exact result.ordered

theorem RectangularDomain.fromBounds_accepts {frame : CoordinateFrame}
    {lower upper : Fin frame.spatialDimension → ℚ} :
    (fromBounds? frame lower upper).isSome = true ↔ ∀ axis, lower axis ≤ upper axis := by
  unfold fromBounds?
  split <;> simp_all

def RectangularDomain.membership {frame : CoordinateFrame} (domain : RectangularDomain frame) :
    Set (Fin frame.spatialDimension → ℚ) :=
  {x | ∀ i, domain.lower i ≤ x i ∧ x i ≤ domain.upper i}

theorem RectangularDomain.mem_membership {frame : CoordinateFrame}
    (domain : RectangularDomain frame) (x : Fin frame.spatialDimension → ℚ) :
    x ∈ domain.membership ↔ ∀ i, domain.lower i ≤ x i ∧ x i ≤ domain.upper i := Iff.rfl

/-- Membership in the admitted rectangle uses the original coordinate bounds. -/
theorem RectangularDomain.mem_fromBounds {frame : CoordinateFrame}
    {lower upper : Fin frame.spatialDimension → ℚ} {result : RectangularDomain frame}
    (accepted : fromBounds? frame lower upper = some result) (point : Fin frame.spatialDimension → ℚ) :
    point ∈ result.membership ↔ ∀ axis, lower axis ≤ point axis ∧ point axis ≤ upper axis := by
  obtain ⟨originalLower, originalUpper⟩ := fromBounds_exact.mp accepted
  rw [result.mem_membership, originalLower, originalUpper]

def RectangularDomain.realMembership {frame : CoordinateFrame} (domain : RectangularDomain frame) :
    Set (Fin frame.spatialDimension → ℝ) :=
  {point | ∀ axis, (domain.lower axis : ℝ) ≤ point axis ∧ point axis ≤ (domain.upper axis : ℝ)}

theorem RectangularDomain.mem_realMembership_rat {frame : CoordinateFrame}
    (domain : RectangularDomain frame) (point : Fin frame.spatialDimension → ℚ) :
    (fun axis => (point axis : ℝ)) ∈ domain.realMembership ↔ point ∈ domain.membership := by
  simp [RectangularDomain.realMembership, RectangularDomain.membership]

theorem RectangularDomain.mem_real_fromBounds {frame : CoordinateFrame}
    {lower upper : Fin frame.spatialDimension → ℚ} {result : RectangularDomain frame}
    (accepted : fromBounds? frame lower upper = some result) (point : Fin frame.spatialDimension → ℝ) :
    point ∈ result.realMembership ↔
      ∀ axis, (lower axis : ℝ) ≤ point axis ∧ point axis ≤ (upper axis : ℝ) := by
  obtain ⟨originalLower, originalUpper⟩ := fromBounds_exact.mp accepted
  simp only [RectangularDomain.realMembership, Set.mem_setOf_eq, originalLower, originalUpper]

theorem RectangularDomain.realMembership_closed {frame : CoordinateFrame}
    (domain : RectangularDomain frame) : IsClosed domain.realMembership := by
  have shape : domain.realMembership =
      ⋂ axis : Fin frame.spatialDimension,
        (fun point : Fin frame.spatialDimension → ℝ => point axis) ⁻¹'
          Set.Icc (domain.lower axis : ℝ) (domain.upper axis : ℝ) := by
    ext point
    simp [RectangularDomain.realMembership]
  rw [shape]
  exact isClosed_iInter fun axis => isClosed_Icc.preimage (continuous_apply axis)

theorem RectangularDomain.realMembership_measurable {frame : CoordinateFrame}
    (domain : RectangularDomain frame) : MeasurableSet domain.realMembership :=
  domain.realMembership_closed.measurableSet

theorem RectangularDomain.realMembership_compact {frame : CoordinateFrame}
    (domain : RectangularDomain frame) : IsCompact domain.realMembership := by
  have shape : domain.realMembership =
      Set.pi Set.univ (fun axis => Set.Icc (domain.lower axis : ℝ) (domain.upper axis : ℝ)) := by
    ext point
    simp only [RectangularDomain.realMembership, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ,
      true_implies, Set.mem_Icc]
  rw [shape]
  exact isCompact_univ_pi fun _ => isCompact_Icc

theorem RectangularDomain.realMembership_lower {frame : CoordinateFrame}
    (domain : RectangularDomain frame) :
    (fun axis => (domain.lower axis : ℝ)) ∈ domain.realMembership := by
  intro axis
  change (domain.lower axis : ℝ) ≤ (domain.lower axis : ℝ) ∧
    (domain.lower axis : ℝ) ≤ (domain.upper axis : ℝ)
  exact ⟨le_rfl, Rat.cast_le.mpr (domain.ordered axis)⟩

theorem RectangularDomain.realMembership_eq_Icc {frame : CoordinateFrame}
    (domain : RectangularDomain frame) :
    domain.realMembership =
      Set.Icc (fun axis => (domain.lower axis : ℝ)) (fun axis => (domain.upper axis : ℝ)) := by
  ext point
  constructor
  · intro inside
    exact ⟨fun axis => (inside axis).1, fun axis => (inside axis).2⟩
  · intro inside axis
    exact ⟨inside.1 axis, inside.2 axis⟩

theorem RectangularDomain.volume_realMembership {frame : CoordinateFrame}
    (domain : RectangularDomain frame) :
    MeasureTheory.volume domain.realMembership =
      ∏ axis : Fin frame.spatialDimension, ENNReal.ofReal ((domain.upper axis : ℝ) - (domain.lower axis : ℝ)) := by
  rw [domain.realMembership_eq_Icc, Real.volume_Icc_pi]

def RectangularDomain.realRegion {frame : CoordinateFrame} (rectangle : RectangularDomain frame)
    {dimension : Nat} (axes : frame.spatialDimension = dimension) : Set (Fin dimension → ℝ) :=
  (fun point axis => point (Fin.cast axes axis)) ⁻¹' rectangle.realMembership

theorem RectangularDomain.realRegion_measurable {frame : CoordinateFrame} (rectangle : RectangularDomain frame)
    {dimension : Nat} (axes : frame.spatialDimension = dimension) :
    MeasurableSet (rectangle.realRegion axes) := by
  apply rectangle.realMembership_measurable.preimage
  exact (continuous_pi fun axis => continuous_apply (Fin.cast axes axis)).measurable

theorem BoundedAffinePhysicalChart.original_rectangle_pushforward {domain : Domain}
    (chart : BoundedAffinePhysicalChart domain) (rectangle : RectangularDomain domain.frame)
    (axes : domain.frame.spatialDimension = 2) :
    let region := rectangle.realRegion axes
    let actual := chart.declaration.chart
    chart.declaration.domain = domain.identifier ∧
      MeasureTheory.Measure.map actual.realMapFin (MeasureTheory.volume.restrict region) =
        ENNReal.ofReal |(actual.matrix.det : ℝ)⁻¹| •
          MeasureTheory.volume.restrict (actual.realMapFin '' region) :=
  ⟨chart.domain_exact, chart.declaration.chart.map_restrict_volume_fin (rectangle.realRegion axes)⟩

theorem BoundedAffinePhysicalChart3.original_rectangle_pushforward {domain : Domain}
    (chart : BoundedAffinePhysicalChart3 domain) (rectangle : RectangularDomain domain.frame)
    (axes : domain.frame.spatialDimension = 3) :
    let region := rectangle.realRegion axes
    let actual := chart.declaration.chart
    chart.declaration.domain = domain.identifier ∧
      MeasureTheory.Measure.map actual.realMapFin (MeasureTheory.volume.restrict region) =
        ENNReal.ofReal |(actual.matrix.det : ℝ)⁻¹| •
          MeasureTheory.volume.restrict (actual.realMapFin '' region) :=
  ⟨chart.domain_exact, chart.declaration.chart.map_restrict_volume_fin (rectangle.realRegion axes)⟩

theorem BoundedAffinePhysicalChart.original_rectangle_weak_form {domain : Domain}
    (chart : BoundedAffinePhysicalChart domain) (rectangle : RectangularDomain domain.frame)
    (axes : domain.frame.spatialDimension = 2)
    (reference physical : GeoLean.General.PhysicalChart.DiffusionFields 2)
    (operator : ∀ point ∈ rectangle.realRegion axes,
      physical.operator (chart.declaration.chart.realMapFin point) =
        chart.declaration.chart.realPhysicalDiffusion (reference.operator point))
    (left : ∀ point ∈ rectangle.realRegion axes,
      physical.left (chart.declaration.chart.realMapFin point) =
        chart.declaration.chart.realPhysicalCovector (reference.left point))
    (right : ∀ point ∈ rectangle.realRegion axes,
      physical.right (chart.declaration.chart.realMapFin point) =
        chart.declaration.chart.realPhysicalCovector (reference.right point))
    (integrable : MeasureTheory.IntegrableOn physical.density
      (chart.declaration.chart.realMapFin '' rectangle.realRegion axes)) :
    let region := rectangle.realRegion axes
    let image := chart.declaration.chart.realMapFin '' region
    chart.declaration.domain = domain.identifier ∧
      MeasureTheory.IntegrableOn reference.density region ∧
      (∫ point in region, reference.density point) = ∫ point in image, physical.density point :=
  ⟨chart.domain_exact, chart.declaration.chart.integral_diffusion_density_on
    (rectangle.realRegion axes) (rectangle.realRegion_measurable axes)
      reference physical operator left right integrable⟩

theorem BoundedAffinePhysicalChart3.original_rectangle_weak_form {domain : Domain}
    (chart : BoundedAffinePhysicalChart3 domain) (rectangle : RectangularDomain domain.frame)
    (axes : domain.frame.spatialDimension = 3)
    (reference physical : GeoLean.General.PhysicalChart.DiffusionFields 3)
    (operator : ∀ point ∈ rectangle.realRegion axes,
      physical.operator (chart.declaration.chart.realMapFin point) =
        chart.declaration.chart.realPhysicalDiffusion (reference.operator point))
    (left : ∀ point ∈ rectangle.realRegion axes,
      physical.left (chart.declaration.chart.realMapFin point) =
        chart.declaration.chart.realPhysicalCovector (reference.left point))
    (right : ∀ point ∈ rectangle.realRegion axes,
      physical.right (chart.declaration.chart.realMapFin point) =
        chart.declaration.chart.realPhysicalCovector (reference.right point))
    (integrable : MeasureTheory.IntegrableOn physical.density
      (chart.declaration.chart.realMapFin '' rectangle.realRegion axes)) :
    let region := rectangle.realRegion axes
    let image := chart.declaration.chart.realMapFin '' region
    chart.declaration.domain = domain.identifier ∧
      MeasureTheory.IntegrableOn reference.density region ∧
      (∫ point in region, reference.density point) = ∫ point in image, physical.density point :=
  ⟨chart.domain_exact, chart.declaration.chart.integral_diffusion_density_on
    (rectangle.realRegion axes) (rectangle.realRegion_measurable axes)
      reference physical operator left right integrable⟩

/-- Chart coordinates act componentwise; this is separate from the fixed-unit
reading conversions in `Scientific.Measures` and `Scientific.UnitScales`. -/
def PhysicalChart.coordinateVector {domain : Domain} (chart : PhysicalChart domain)
    {dimension : Nat} (coordinate : Fin dimension → ℚ) : Fin dimension → ℚ :=
  fun i => chart.coordinate (coordinate i)

theorem PhysicalChart.coordinateVector_zero {domain : Domain} (chart : PhysicalChart domain)
    {dimension : Nat} : chart.coordinateVector (fun _ => 0 : Fin dimension → ℚ) = (fun _ => 0) := by
  funext i
  exact chart.coordinate_zero

/-- A checked historical affine-unit adapter has both point and difference
readings.  The point origin is explicit and the difference offset is zero. -/
structure ResolvedAffineUnit where
  source : AffineUnit
  origin : String
  dimension_valid : GeoLean.Scientific.Measures.dimensionValid source.dimension
  origin_valid : GeoLean.Scientific.Measures.digestSyntax origin = true
  scale_positive : 0 < (source.scale : ℚ)

def ResolvedAffineUnit.pointUnit (unit : ResolvedAffineUnit) : GeoLean.Scientific.Measures.Unit where
  type := .point unit.source.dimension unit.origin
  scale := unit.source.scale
  offset := unit.source.offset

def ResolvedAffineUnit.differenceUnit (unit : ResolvedAffineUnit) : GeoLean.Scientific.Measures.Unit where
  type := .difference unit.source.dimension
  scale := unit.source.scale
  offset := 0

theorem ResolvedAffineUnit.point_valid (unit : ResolvedAffineUnit) : unit.pointUnit.Valid := by
  exact ⟨⟨unit.dimension_valid, unit.origin_valid⟩, unit.scale_positive, trivial⟩

theorem ResolvedAffineUnit.difference_valid (unit : ResolvedAffineUnit) : unit.differenceUnit.Valid := by
  exact ⟨unit.dimension_valid, unit.scale_positive, rfl⟩

theorem ResolvedAffineUnit.difference_offset (unit : ResolvedAffineUnit) :
    unit.differenceUnit.offset = 0 := rfl

theorem ResolvedAffineUnit.point_reading_roundtrip (unit : ResolvedAffineUnit)
    (reading : GeoLean.Scientific.Measures.Reading unit.pointUnit ℝ) :
    GeoLean.Scientific.Measures.fromReference unit.pointUnit
      (GeoLean.Scientific.Measures.toReference unit.pointUnit reading) = reading :=
  GeoLean.Scientific.Measures.from_to_reference unit.pointUnit unit.point_valid reading

theorem ResolvedAffineUnit.difference_reading_roundtrip (unit : ResolvedAffineUnit)
    (reading : GeoLean.Scientific.Measures.Reading unit.differenceUnit ℝ) :
    GeoLean.Scientific.Measures.fromReference unit.differenceUnit
      (GeoLean.Scientific.Measures.toReference unit.differenceUnit reading) = reading :=
  GeoLean.Scientific.Measures.from_to_reference unit.differenceUnit unit.difference_valid reading

/-- A source-indexed model whose solutions are an actual variational set. -/
structure VariationalModel (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  source : SourceIndex
  problem : GeoLean.FEM.Variational.Problem V

def VariationalModel.solutionSet {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (model : VariationalModel V) : Set V :=
  GeoLean.Scientific.VariationalTransport.solutionSet model.problem

def VariationalModel.outputTarget {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (model : VariationalModel V) (output : V →L[ℝ] ℝ) : Set ℝ :=
  GeoLean.Scientific.VariationalTransport.outputTarget model.problem output

/-- Unique targets promise existence and uniqueness; set-valued targets promise
only nonemptiness.  Both are properties of the actual output image. -/
def TargetMode.Valid {Output : Type} (mode : TargetMode) (values : Set Output) : Prop :=
  match mode with
  | .unique => ∃! value, value ∈ values
  | .setValued => values.Nonempty

/-- Injectivity on the actual output set preserves either declared target mode. -/
theorem TargetMode.valid_image_iff {α β : Type} (mode : TargetMode)
    {values : Set α} {convert : α → β} (injective : Set.InjOn convert values) :
    mode.Valid (convert '' values) ↔ mode.Valid values := by
  cases mode with
  | setValued => simp [TargetMode.Valid]
  | unique =>
    change (∃! value, value ∈ convert '' values) ↔ ∃! value, value ∈ values
    constructor
    · rintro ⟨_, ⟨source, member, rfl⟩, unique⟩
      refine ⟨source, member, fun other otherMember => ?_⟩
      exact injective otherMember member (unique (convert other) ⟨other, otherMember, rfl⟩)
    · rintro ⟨source, member, unique⟩
      refine ⟨convert source, ⟨source, member, rfl⟩, ?_⟩
      rintro _ ⟨other, otherMember, rfl⟩
      rw [unique other otherMember]

structure ResolvedVariationalTarget {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (model : VariationalModel V) where
  source : SourceIndex
  output : V →L[ℝ] ℝ
  mode : TargetMode
  mode_valid : mode.Valid (model.outputTarget output)

def ResolvedVariationalTarget.values {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {model : VariationalModel V} (target : ResolvedVariationalTarget model) : Set ℝ :=
  model.outputTarget target.output

theorem ResolvedVariationalTarget.mode_holds {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {model : VariationalModel V}
    (target : ResolvedVariationalTarget model) : target.mode.Valid target.values :=
  target.mode_valid

/-- Two distinct realized outputs require the explicit set-valued target mode. -/
theorem ResolvedVariationalTarget.nonunique_requires_setValued {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {model : VariationalModel V} (target : ResolvedVariationalTarget model)
    {first second : ℝ} (firstMember : first ∈ target.values) (secondMember : second ∈ target.values)
    (distinct : first ≠ second) : target.mode = .setValued := by
  cases mode : target.mode with
  | unique =>
    have valid := target.mode_valid
    rw [mode, TargetMode.Valid] at valid
    obtain ⟨_, _, unique⟩ := valid
    exact False.elim (distinct ((unique first firstMember).trans (unique second secondMember).symm))
  | setValued => rfl

theorem ResolvedVariationalTarget.values_nonempty {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {model : VariationalModel V} (target : ResolvedVariationalTarget model) :
    target.values.Nonempty := by
  have valid := target.mode_valid
  cases mode : target.mode with
  | unique =>
    rw [mode, TargetMode.Valid] at valid
    obtain ⟨value, member, _⟩ := valid
    exact ⟨value, member⟩
  | setValued =>
    simpa only [mode, TargetMode.Valid] using valid

theorem ResolvedVariationalTarget.actual_solution_exists {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {model : VariationalModel V} (target : ResolvedVariationalTarget model) :
    model.solutionSet.Nonempty := by
  obtain ⟨_, state, solution, _⟩ := target.values_nonempty
  exact ⟨state, solution⟩

/-- A model without an actual solving state admits neither target mode. -/
theorem ResolvedVariationalTarget.isEmpty_of_no_solution {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {model : VariationalModel V} (empty : ¬ model.solutionSet.Nonempty) :
    IsEmpty (ResolvedVariationalTarget model) :=
  ⟨fun target => empty target.actual_solution_exists⟩

theorem ResolvedVariationalTarget.defined_values {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (model : VariationalModel V) (output : V →L[ℝ] ℝ)
    (defined : model.problem.Defined) :
    ∃! value, value ∈ model.outputTarget output :=
  GeoLean.Scientific.VariationalTransport.outputTarget_unique model.problem output defined

/-- A semantic world realizes the original model through actual solving states. -/
structure VariationalRealization {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (model : VariationalModel V) (world : World) where
  state : world.Carrier → V
  solves : ∀ member, state member ∈ model.solutionSet

theorem VariationalRealization.actual_solution_exists {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {model : VariationalModel V} {world : World}
    (realization : VariationalRealization model world) : model.solutionSet.Nonempty := by
  obtain ⟨member⟩ := world.nonempty
  exact ⟨realization.state member, realization.solves member⟩

/-- An inhabited realizing world reaches an actual value of the selected target. -/
theorem ResolvedVariationalTarget.world_realizes_value {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {model : VariationalModel V} {world : World}
    (target : ResolvedVariationalTarget model) (realization : VariationalRealization model world) :
    ∃ member : world.Carrier, target.output (realization.state member) ∈ target.values := by
  obtain ⟨member⟩ := world.nonempty
  exact ⟨member, realization.state member, realization.solves member, rfl⟩

section VariationalOutputTransport

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
variable {sourceModel : VariationalModel V} {destination : VariationalModel W}

/-- Transport a resolved target along an actual checked output map. -/
def ResolvedVariationalTarget.transportOutput (target : ResolvedVariationalTarget sourceModel)
    (transport : GeoLean.Scientific.VariationalTransport.Transport sourceModel.problem destination.problem)
    (destinationSource : SourceIndex) (destinationOutput : W →L[ℝ] ℝ) (convert : ℝ → ℝ)
    (outputMap : ∀ state ∈ sourceModel.solutionSet,
      destinationOutput (transport.map state) = convert (target.output state))
    (injective : Set.InjOn convert target.values) : ResolvedVariationalTarget destination where
  source := destinationSource
  output := destinationOutput
  mode := target.mode
  mode_valid := by
    have image := transport.outputTarget_image target.output destinationOutput convert outputMap
    change target.mode.Valid
      (GeoLean.Scientific.VariationalTransport.outputTarget destination.problem destinationOutput)
    rw [image]
    exact (TargetMode.valid_image_iff target.mode injective).mpr target.mode_valid

theorem ResolvedVariationalTarget.transportOutput_exact (target : ResolvedVariationalTarget sourceModel)
    (transport : GeoLean.Scientific.VariationalTransport.Transport sourceModel.problem destination.problem)
    (destinationSource : SourceIndex) (destinationOutput : W →L[ℝ] ℝ) (convert : ℝ → ℝ)
    (outputMap : ∀ state ∈ sourceModel.solutionSet,
      destinationOutput (transport.map state) = convert (target.output state))
    (injective : Set.InjOn convert target.values) :
    let result :=
      target.transportOutput transport destinationSource destinationOutput convert outputMap injective
    result.source = destinationSource ∧ result.mode = target.mode ∧ result.values = convert '' target.values :=
  ⟨rfl, rfl, transport.outputTarget_image target.output destinationOutput convert outputMap⟩

end VariationalOutputTransport

/-- Actual solution/QoI set transport between two source-indexed variational
models.  Candidate data plays no role in either side of the equality. -/
theorem variational_target_transport {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (source : VariationalModel V) (destination : VariationalModel W)
    (transport : GeoLean.Scientific.VariationalTransport.Transport source.problem destination.problem)
    (sourceOutput : V →L[ℝ] ℝ) (destinationOutput : W →L[ℝ] ℝ)
    (outputMap : ∀ value, destinationOutput (transport.map value) = sourceOutput value) :
    destination.outputTarget destinationOutput = source.outputTarget sourceOutput :=
  transport.outputTarget sourceOutput destinationOutput outputMap

/-! Closed original-byte context ingress.  A native correspondence binds each
source/request/conclusion triple, while semantic obligations remain attached to
that exact source.  Projection to a consumer view cannot discard them. -/
structure ContextObligation where
  declaration : String
  source : String
  kind : String
  deriving DecidableEq, Repr

structure KernelBoundDenotation where
  source : SourceIndex
  requestDigest : String
  conclusionDigest : String
  obligations : List ContextObligation
  obligations_source : ∀ obligation, obligation ∈ obligations →
    obligation.source = source.digest

structure ContextConsumerView where
  source : SourceIndex
  requestDigest : String
  conclusionDigest : String
  obligations : List ContextObligation

/-- The public projection retains the complete binding and obligation list. -/
def KernelBoundDenotation.consumerView (entry : KernelBoundDenotation) : ContextConsumerView where
  source := entry.source
  requestDigest := entry.requestDigest
  conclusionDigest := entry.conclusionDigest
  obligations := entry.obligations

theorem KernelBoundDenotation.consumerView_obligations (entry : KernelBoundDenotation) :
    entry.consumerView.obligations = entry.obligations := rfl

theorem KernelBoundDenotation.consumerView_binding (entry : KernelBoundDenotation) :
    entry.consumerView.source = entry.source ∧
    entry.consumerView.requestDigest = entry.requestDigest ∧
    entry.consumerView.conclusionDigest = entry.conclusionDigest := by
  exact ⟨rfl, rfl, rfl⟩

structure ClosedContextIngress where
  entries : List KernelBoundDenotation

/-- Whole-context obligations are exactly the concatenation of entry obligations. -/
def ClosedContextIngress.obligations (ingress : ClosedContextIngress) : List ContextObligation :=
  ingress.entries.flatMap KernelBoundDenotation.obligations

theorem ClosedContextIngress.mem_obligations (ingress : ClosedContextIngress)
    (obligation : ContextObligation) :
    obligation ∈ ingress.obligations ↔
      ∃ entry, entry ∈ ingress.entries ∧ obligation ∈ entry.obligations := by
  simp [ClosedContextIngress.obligations]

theorem ClosedContextIngress.obligation_source_exact (ingress : ClosedContextIngress)
    (obligation : ContextObligation) (membership : obligation ∈ ingress.obligations) :
    ∃ entry, entry ∈ ingress.entries ∧ obligation.source = entry.source.digest := by
  rcases (ingress.mem_obligations obligation).mp membership with ⟨entry, entry_mem, obligation_mem⟩
  exact ⟨entry, entry_mem, entry.obligations_source obligation obligation_mem⟩

#print axioms KernelBoundDenotation.consumerView_obligations
#print axioms KernelBoundDenotation.consumerView_binding
#print axioms ClosedContextIngress.mem_obligations
#print axioms ClosedContextIngress.obligation_source_exact
#print axioms rationalDimension_injective
#print axioms rationalDimension_product
#print axioms TensorType.apply_zero
#print axioms TensorType.apply_add
#print axioms VectorType.check_accepts
#print axioms VectorType.check_source
#print axioms TensorType.check_accepts
#print axioms TensorType.check_source
#print axioms TensorType.contractValue_coordinate
#print axioms TensorType.contract_indices
#print axioms TensorType.contract_exact
#print axioms TensorType.contract_accepts
#print axioms RectangularDomain.fromBounds_exact
#print axioms RectangularDomain.fromBounds_accepts
#print axioms RectangularDomain.mem_membership
#print axioms RectangularDomain.mem_fromBounds
#print axioms RectangularDomain.mem_realMembership_rat
#print axioms RectangularDomain.mem_real_fromBounds
#print axioms RectangularDomain.realMembership_closed
#print axioms RectangularDomain.realMembership_measurable
#print axioms RectangularDomain.realMembership_compact
#print axioms RectangularDomain.realMembership_lower
#print axioms RectangularDomain.realMembership_eq_Icc
#print axioms RectangularDomain.volume_realMembership
#print axioms RectangularDomain.realRegion_measurable
#print axioms BoundedAffinePhysicalChart.original_rectangle_pushforward
#print axioms BoundedAffinePhysicalChart3.original_rectangle_pushforward
#print axioms BoundedAffinePhysicalChart.original_rectangle_weak_form
#print axioms BoundedAffinePhysicalChart3.original_rectangle_weak_form
#print axioms PhysicalChart.coordinateVector_zero
#print axioms ResolvedAffineUnit.point_valid
#print axioms ResolvedAffineUnit.difference_valid
#print axioms ResolvedAffineUnit.difference_offset
#print axioms ResolvedAffineUnit.point_reading_roundtrip
#print axioms ResolvedAffineUnit.difference_reading_roundtrip
#print axioms TargetMode.valid_image_iff
#print axioms ResolvedVariationalTarget.mode_holds
#print axioms ResolvedVariationalTarget.nonunique_requires_setValued
#print axioms ResolvedVariationalTarget.values_nonempty
#print axioms ResolvedVariationalTarget.actual_solution_exists
#print axioms ResolvedVariationalTarget.isEmpty_of_no_solution
#print axioms ResolvedVariationalTarget.defined_values
#print axioms VariationalRealization.actual_solution_exists
#print axioms ResolvedVariationalTarget.world_realizes_value
#print axioms ResolvedVariationalTarget.transportOutput_exact
#print axioms variational_target_transport
#print axioms substituteReference_nil
#print axioms substituteReference_of_absent
#print axioms VectorType.substitute_preserves_shape
#print axioms uniqueValue_spec
#print axioms uniqueValue_eq
#print axioms numerical_fields_cannot_change_target
#print axioms DifferenceTransform.apply_zero
#print axioms TimedFrameTransform.dist_at_time
#print axioms TimedFrameTransform.norm_at_time
#print axioms TimedFrameTransform.checkAt_exact
#print axioms TimedFrameTransform.checked_distance
#print axioms DifferenceTransform.reverse_apply_apply
#print axioms DifferenceTransform.apply_reverse_apply
#print axioms TensorType.contract_unit
#print axioms TypedBoundary.check_accepts
#print axioms TypedBoundary.check_source
#print axioms TypedBoundary.check_dirichlet_unit
#print axioms TypedBoundary.dirichlet_unit
#print axioms ScientificSpace.check_accepts
#print axioms ScientificSpace.check_source
#print axioms FunctionSpace.check_accepts
#print axioms FunctionSpace.check_source
#print axioms ProbabilityLaw.check_source
#print axioms RandomVariable.check_source
#print axioms FunctionNorm.check_accepts
#print axioms FunctionNorm.energy_weight_positive
#print axioms FunctionNorm.energy_requires_h1
#print axioms FunctionNorm.check_source
#print axioms FunctionNorm.checked_energy_requires_h1
#print axioms ConstitutiveLaw.check
#print axioms ConstitutiveLaw.check_source
#print axioms ConstitutiveLaw.checked_flux_type
#print axioms ConstitutiveLaw.flux_unit_from_contraction
#print axioms SteadyConservation.check
#print axioms SteadyConservation.check_source
#print axioms SteadyConservation.checked_signatures
#print axioms SteadyConservation.source_matches_divergence
#print axioms PhysicalModel.check_accepts
#print axioms PhysicalModel.check_source
#print axioms PhysicalModel.process_is_declared
#print axioms TypedQoi.check_source
#print axioms Transport.check_maps
#print axioms TypedQoi.target_unit
#print axioms PhysicalChart.coordinate_zero
#print axioms PhysicalChart.jacobian_positive
#print axioms PhysicalChart.physicalVolume_eq
#print axioms BoundedAffinePhysicalChart.change_of_variables
#print axioms BoundedAffinePhysicalChart3.change_of_variables
#print axioms L2SquaredTransport.physicalWeight_positive
#print axioms EnergySquaredTransport.physicalWeight_positive
#print axioms admitted_world_is_nonempty
#print axioms every_constructor_is_registered
#print axioms denotation_is_source_indexed

end GeoLean.General
