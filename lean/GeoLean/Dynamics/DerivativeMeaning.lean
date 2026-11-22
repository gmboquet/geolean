import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
import GeoLean.General.ScientificTypes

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

#print axioms Quadratic.hasDerivAt
#print axioms Quadratic.derivative_unique
#print axioms Domain.forward_enclosed
#print axioms Domain.derivative_enclosed
#print axioms derivative_dimension_meaning
#print axioms Declaration.eligible_dimension

end GeoLean.Dynamics.DerivativeMeaning
