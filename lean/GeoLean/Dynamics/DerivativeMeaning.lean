import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import GeoLean.General.ScientificTypes
import GeoLean.Scientific.MeasureSource

/-! Ordinary derivatives of a source-selected smooth scalar profile. -/
namespace GeoLean.Dynamics.DerivativeMeaning

structure Affine where
  slope : ℚ
  offset : ℚ
  deriving DecidableEq

noncomputable def Affine.at (affine : Affine) (point : ℝ) : ℝ :=
  (affine.slope : ℝ) * point + (affine.offset : ℝ)

structure Quadratic where
  square : ℚ
  linear : ℚ
  offset : ℚ
  deriving DecidableEq

noncomputable def Quadratic.at (quadratic : Quadratic) (point : ℝ) : ℝ :=
  (quadratic.square : ℝ) * point ^ 2 + (quadratic.linear : ℝ) * point + (quadratic.offset : ℝ)

def Quadratic.derivative (quadratic : Quadratic) : Affine :=
  ⟨2 * quadratic.square, quadratic.linear⟩

/-- The analytic derivative is derived from the exact primal coefficients. -/
theorem Quadratic.hasDerivAt (quadratic : Quadratic) (point : ℝ) :
    HasDerivAt quadratic.at (quadratic.derivative.at point) point := by
  have sq := ((hasDerivAt_id point).pow 2).const_mul (quadratic.square : ℝ)
  have lin := (hasDerivAt_id point).const_mul (quadratic.linear : ℝ)
  have calculated := (sq.add lin).add_const (quadratic.offset : ℝ)
  convert calculated using 1
  simp [Affine.at, Quadratic.derivative]
  ring

theorem Quadratic.derivative_unique (quadratic : Quadratic) (point sensitivity : ℝ)
    (evidence : HasDerivAt quadratic.at sensitivity point) :
    sensitivity = quadratic.derivative.at point :=
  evidence.unique (quadratic.hasDerivAt point)

structure Domain where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq

def Domain.extent (domain : Domain) : ℚ := max |domain.lower| |domain.upper|

theorem Domain.abs_le_extent (domain : Domain) {point : ℝ}
    (support : point ∈ Set.Icc (domain.lower : ℝ) (domain.upper : ℝ)) :
    |point| ≤ (domain.extent : ℝ) := by
  rw [Domain.extent, Rat.cast_max, Rat.cast_abs, Rat.cast_abs]
  apply abs_le.mpr
  constructor
  · have lower := le_max_left |(domain.lower : ℝ)| |(domain.upper : ℝ)|
    exact (neg_le_neg lower).trans ((neg_abs_le _).trans support.1)
  · exact support.2.trans ((le_abs_self _).trans (le_max_right _ _))

def Domain.forwardRadius (domain : Domain) (primal approximation : Quadratic) : ℚ :=
  |approximation.square - primal.square| * domain.extent ^ 2 +
    |approximation.linear - primal.linear| * domain.extent + |approximation.offset - primal.offset|

def Domain.derivativeRadius (domain : Domain) (primal approximation : Quadratic) : ℚ :=
  2 * |approximation.square - primal.square| * domain.extent + |approximation.linear - primal.linear|

theorem Domain.forward_enclosed (domain : Domain) (primal approximation : Quadratic)
    {point : ℝ} (support : point ∈ Set.Icc (domain.lower : ℝ) (domain.upper : ℝ)) :
    |approximation.at point - primal.at point| ≤ (domain.forwardRadius primal approximation : ℝ) := by
  let square := (approximation.square : ℝ) - (primal.square : ℝ)
  let linear := (approximation.linear : ℝ) - (primal.linear : ℝ)
  let offset := (approximation.offset : ℝ) - (primal.offset : ℝ)
  have exactDifference : approximation.at point - primal.at point =
      square * point ^ 2 + linear * point + offset := by
    unfold Quadratic.at
    dsimp [square, linear, offset]
    ring
  have extent := domain.abs_le_extent support
  rw [exactDifference]
  calc
    _ ≤ (|square * point ^ 2| + |linear * point|) + |offset| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ = |square| * |point| ^ 2 + |linear| * |point| + |offset| := by rw [abs_mul, abs_pow, abs_mul]
    _ ≤ |square| * (domain.extent : ℝ) ^ 2 + |linear| * (domain.extent : ℝ) + |offset| :=
      add_le_add_right (add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) extent 2) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left extent (abs_nonneg _))) _
    _ = _ := by
      simp only [Domain.forwardRadius, Rat.cast_abs, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_add,
        square, linear, offset]

theorem Domain.derivative_enclosed (domain : Domain) (primal approximation : Quadratic)
    {point : ℝ} (support : point ∈ Set.Icc (domain.lower : ℝ) (domain.upper : ℝ)) :
    |approximation.derivative.at point - primal.derivative.at point| ≤
      (domain.derivativeRadius primal approximation : ℝ) := by
  let square := (approximation.square : ℝ) - (primal.square : ℝ)
  let linear := (approximation.linear : ℝ) - (primal.linear : ℝ)
  have exactDifference : approximation.derivative.at point - primal.derivative.at point =
      (2 * square) * point + linear := by
    simp only [Affine.at, Quadratic.derivative, Rat.cast_mul, Rat.cast_ofNat, square, linear]
    ring
  rw [exactDifference]
  calc
    _ ≤ |2 * square * point| + |linear| := abs_add_le _ _
    _ = (2 * |square|) * |point| + |linear| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ (2 * |square|) * (domain.extent : ℝ) + |linear| :=
      add_le_add_right (mul_le_mul_of_nonneg_left (domain.abs_le_extent support) (by positivity)) _
    _ = _ := by
      simp only [Domain.derivativeRadius, Rat.cast_abs, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat,
        Rat.cast_add, square, linear]

open GeoLean.General (SourceIndex)
open GeoLean.Scientific.Dimensions (embed)

def derivativeDimension (output input : GeoLean.Dimension) : GeoLean.Dimension :=
  ⟨output.length - input.length, output.mass - input.mass, output.time - input.time,
    output.current - input.current, output.temperature - input.temperature,
    output.amount - input.amount, output.luminousIntensity - input.luminousIntensity⟩

theorem derivative_dimension_meaning (output input : GeoLean.Dimension) :
    embed (derivativeDimension output input) = embed output - embed input := by
  funext axis
  fin_cases axis <;> simp [derivativeDimension, embed]

inductive Notion where
  | ordinary
  | weak
  | eventTime
  | stochastic
  deriving DecidableEq

inductive ApproximationRelation where
  | analytic
  | finiteDifference
  | surrogate
  deriving DecidableEq

inductive Applicability where
  | notApplicable
  | supplied (original : SourceIndex)
  deriving DecidableEq

structure Declaration where
  primalSource : SourceIndex
  approximationSource : SourceIndex
  differentiationVariable : SourceIndex
  normalization : SourceIndex
  variableDimension : GeoLean.Dimension
  outputDimension : GeoLean.Dimension
  slopeDimension : GeoLean.Dimension
  domain : Domain
  primal : Quadratic
  approximation : Quadratic
  notion : Notion
  relation : ApproximationRelation
  eventAndReset : Applicability
  implicitSolve : Applicability
  estimatorStatistics : Applicability
  deriving DecidableEq

/-- This verifier applies to the ordinary analytic profile with normalized
coordinates. An irrelevant effect must be explicitly marked nonapplicable. -/
def Declaration.Eligible (declared : Declaration) : Prop :=
  declared.notion = .ordinary ∧ declared.relation = .analytic ∧ declared.domain.lower < declared.domain.upper ∧
    declared.slopeDimension = derivativeDimension declared.outputDimension declared.variableDimension ∧
    declared.eventAndReset = .notApplicable ∧ declared.implicitSolve = .notApplicable ∧
    declared.estimatorStatistics = .notApplicable

instance (declared : Declaration) : Decidable declared.Eligible := by
  unfold Declaration.Eligible
  infer_instance

theorem Declaration.eligible_dimension {declared : Declaration} (admitted : declared.Eligible) :
    embed declared.slopeDimension = embed declared.outputDimension - embed declared.variableDimension := by
  rw [admitted.2.2.2.1, derivative_dimension_meaning]

structure Request where
  declaration : Declaration
  maximumForward : ℚ
  maximumDerivative : ℚ
  deriving DecidableEq

structure Report where
  primalDerivative : Affine
  approximationDerivative : Affine
  forwardError : ℚ
  derivativeError : ℚ
  deriving DecidableEq

structure Packet where
  declaration : Declaration
  report : Report
  deriving DecidableEq

open GeoLean.Wire

private def source? (value : Value) : Option SourceIndex := do
  let fields ← Fields.object? ["sha256", "bytes"] value
  let .string digest ← Fields.field? fields "sha256" | none
  let .integer bytes ← Fields.field? fields "bytes" | none
  guard (GeoLean.Scientific.Measures.digestSyntax digest ∧ 0 < bytes)
  return ⟨digest, bytes.toNat⟩

private def rational := Fields.rational? 256

private def model? (value : Value) : Option (SourceIndex × Quadratic) := do
  let fields ← Fields.object? ["original", "square", "linear", "offset"] value
  let original ← source? (← Fields.field? fields "original")
  return (original, ⟨← rational (← Fields.field? fields "square"),
    ← rational (← Fields.field? fields "linear"), ← rational (← Fields.field? fields "offset")⟩)

private def domain? (value : Value) : Option Domain := do
  let fields ← Fields.object? ["lower", "upper"] value
  return ⟨← rational (← Fields.field? fields "lower"), ← rational (← Fields.field? fields "upper")⟩

private def notion? : Value → Option Notion
  | .string "ordinary" => some .ordinary
  | .string "weak" => some .weak
  | .string "event_time" => some .eventTime
  | .string "stochastic" => some .stochastic
  | _ => none

private def relation? : Value → Option ApproximationRelation
  | .string "analytic" => some .analytic
  | .string "finite_difference" => some .finiteDifference
  | .string "surrogate" => some .surrogate
  | _ => none

private def applicable? : Value → Option Applicability
  | .string "not_applicable" => some .notApplicable
  | value => do
    let fields ← Fields.object? ["evidence"] value
    return .supplied (← source? (← Fields.field? fields "evidence"))

def decodeDeclaration (value : Value) : Option Declaration := do
  let fields ← Fields.object? ["primal", "approximation", "differentiation_variable", "normalization",
    "units", "domain", "derivative_notion", "approximation_relation", "evidence"] value
  let (primalSource, primal) ← model? (← Fields.field? fields "primal")
  let (approximationSource, approximation) ← model? (← Fields.field? fields "approximation")
  let binding ← source? (← Fields.field? fields "differentiation_variable")
  let normalization ← source? (← Fields.field? fields "normalization")
  let units ← Fields.object? ["variable", "output", "derivative"] (← Fields.field? fields "units")
  let inputUnit ← GeoLean.Scientific.MeasureSource.dimension? (← Fields.field? units "variable")
  let outputUnit ← GeoLean.Scientific.MeasureSource.dimension? (← Fields.field? units "output")
  let slopeUnit ← GeoLean.Scientific.MeasureSource.dimension? (← Fields.field? units "derivative")
  let domain ← domain? (← Fields.field? fields "domain")
  let notion ← notion? (← Fields.field? fields "derivative_notion")
  let relation ← relation? (← Fields.field? fields "approximation_relation")
  let evidence ← Fields.object? ["event_and_reset", "implicit_solve", "estimator_statistics"]
    (← Fields.field? fields "evidence")
  return ⟨primalSource, approximationSource, binding, normalization, inputUnit, outputUnit, slopeUnit,
    domain, primal, approximation, notion, relation,
    ← applicable? (← Fields.field? evidence "event_and_reset"),
    ← applicable? (← Fields.field? evidence "implicit_solve"),
    ← applicable? (← Fields.field? evidence "estimator_statistics")⟩

private def affine? (value : Value) : Option Affine := do
  let fields ← Fields.object? ["slope", "offset"] value
  return ⟨← rational (← Fields.field? fields "slope"), ← rational (← Fields.field? fields "offset")⟩

def decodeRequest (value : Value) : Option Request := do
  let fields ← Fields.object? ["format", "declaration", "maximum_forward_error", "maximum_derivative_error"] value
  Fields.literal? "geolean-scalar-analytic-derivative-request/1" (← Fields.field? fields "format")
  return ⟨← decodeDeclaration (← Fields.field? fields "declaration"),
    ← rational (← Fields.field? fields "maximum_forward_error"),
    ← rational (← Fields.field? fields "maximum_derivative_error")⟩

def decodePacket (value : Value) : Option Packet := do
  let fields ← Fields.object? ["format", "declaration", "report"] value
  Fields.literal? "geolean-scalar-analytic-derivative/1" (← Fields.field? fields "format")
  let declaration ← decodeDeclaration (← Fields.field? fields "declaration")
  let report ← Fields.object? ["primal_derivative", "approximation_derivative", "forward_error", "derivative_error"]
    (← Fields.field? fields "report")
  return ⟨declaration, ⟨← affine? (← Fields.field? report "primal_derivative"),
    ← affine? (← Fields.field? report "approximation_derivative"),
    ← rational (← Fields.field? report "forward_error"), ← rational (← Fields.field? report "derivative_error")⟩⟩

theorem original_documents {requestBytes packetBytes : List UInt8} {limits : Limits}
    {request : Request} {packet : Packet}
    (readRequest : Fields.decodeBytes decodeRequest requestBytes limits = some request)
    (readPacket : Fields.decodeBytes decodePacket packetBytes limits = some packet) :
    (∃ value, Grammar.ByteDocument requestBytes value ∧ Grammar.Admissible limits requestBytes value ∧
      decodeRequest value = some request) ∧
    (∃ value, Grammar.ByteDocument packetBytes value ∧ Grammar.Admissible limits packetBytes value ∧
      decodePacket value = some packet) :=
  ⟨Fields.decodeBytes_sound readRequest, Fields.decodeBytes_sound readPacket⟩

def Declaration.report (declared : Declaration) : Report :=
  ⟨declared.primal.derivative, declared.approximation.derivative,
    declared.domain.forwardRadius declared.primal declared.approximation,
    declared.domain.derivativeRadius declared.primal declared.approximation⟩

inductive Failure where
  | requestRejected
  | packetRejected
  | scopeMismatch
  | unsupportedProfile
  | reportMismatch
  | forwardErrorExceeded
  | derivativeErrorExceeded
  deriving DecidableEq, Repr

structure Certificate (requestBytes packetBytes : List UInt8) (limits : Limits) where
  request : Request
  packet : Packet
  original_request : Fields.decodeBytes decodeRequest requestBytes limits = some request
  original_packet : Fields.decodeBytes decodePacket packetBytes limits = some packet
  exact_scope : packet.declaration = request.declaration
  eligible : request.declaration.Eligible
  exact_report : packet.report = request.declaration.report
  forward_limit : packet.report.forwardError ≤ request.maximumForward
  derivative_limit : packet.report.derivativeError ≤ request.maximumDerivative

def replay (requestBytes packetBytes : List UInt8) (limits : Limits) :
    Except Failure (Certificate requestBytes packetBytes limits) :=
  match requested : Fields.decodeBytes decodeRequest requestBytes limits with
  | none => .error .requestRejected
  | some request =>
    match submitted : Fields.decodeBytes decodePacket packetBytes limits with
    | none => .error .packetRejected
    | some packet =>
      if scope : packet.declaration = request.declaration then
        if eligible : request.declaration.Eligible then
          if report : packet.report = request.declaration.report then
            if forward : packet.report.forwardError ≤ request.maximumForward then
              if derivative : packet.report.derivativeError ≤ request.maximumDerivative then
                .ok ⟨request, packet, requested, submitted, scope, eligible, report, forward, derivative⟩
              else .error .derivativeErrorExceeded
            else .error .forwardErrorExceeded
          else .error .reportMismatch
        else .error .unsupportedProfile
      else .error .scopeMismatch

theorem Certificate.real_errors {requestBytes packetBytes limits}
    (checked : Certificate requestBytes packetBytes limits) {point : ℝ}
    (inDomain : point ∈ Set.Icc (checked.request.declaration.domain.lower : ℝ)
      (checked.request.declaration.domain.upper : ℝ)) :
    let scope := checked.request.declaration
    HasDerivAt scope.primal.at (checked.packet.report.primalDerivative.at point) point ∧
    HasDerivAt scope.approximation.at (checked.packet.report.approximationDerivative.at point) point ∧
    |scope.approximation.at point - scope.primal.at point| ≤ (checked.packet.report.forwardError : ℝ) ∧
    |checked.packet.report.approximationDerivative.at point - checked.packet.report.primalDerivative.at point| ≤
      (checked.packet.report.derivativeError : ℝ) := by
  dsimp only
  rw [checked.exact_report]
  let scope := checked.request.declaration
  exact ⟨scope.primal.hasDerivAt point, scope.approximation.hasDerivAt point,
    scope.domain.forward_enclosed scope.primal scope.approximation inDomain,
    scope.domain.derivative_enclosed scope.primal scope.approximation inDomain⟩

theorem Certificate.independent_limits {requestBytes packetBytes limits}
    (checked : Certificate requestBytes packetBytes limits) :
    (checked.packet.report.forwardError : ℝ) ≤ (checked.request.maximumForward : ℝ) ∧
      (checked.packet.report.derivativeError : ℝ) ≤ (checked.request.maximumDerivative : ℝ) := by
  exact ⟨by exact_mod_cast checked.forward_limit, by exact_mod_cast checked.derivative_limit⟩

#print axioms Quadratic.hasDerivAt
#print axioms Quadratic.derivative_unique
#print axioms Domain.forward_enclosed
#print axioms Domain.derivative_enclosed
#print axioms derivative_dimension_meaning
#print axioms Declaration.eligible_dimension
#print axioms original_documents
#print axioms Certificate.real_errors
#print axioms Certificate.independent_limits

end GeoLean.Dynamics.DerivativeMeaning
