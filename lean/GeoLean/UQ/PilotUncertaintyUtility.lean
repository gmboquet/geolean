import GeoLean.UQ.ForwardSource
import GeoLean.General.ScientificTypes
import GeoLean.UQ.CalibratedPosteriorBounds

/-! Exact precision criteria for one graph output, physical scale and
scientific alternative. The caller supplies the scoped coverage and
posterior proofs used to obtain the observations. -/
namespace GeoLean.UQ.PilotUncertaintyUtility

open GeoLean.General (SourceIndex)
open GeoLean.UQ.ForwardSource (Interval)
open GeoLean.UQ.CalibratedPosteriorBounds (Direction)

structure Scope where
  graph : SourceIndex
  target : SourceIndex
  spatialSupport : SourceIndex
  timeSupport : SourceIndex
  history : String
  prior : String
  mode : String
  inverseTarget : String
  inverseOrder : Direction
  deriving DecidableEq

structure Criterion where
  scope : Scope
  minimumCoverage : ℚ
  maximumForwardWidth : ℚ
  maximumInverseWidth : ℚ
  deriving DecidableEq

structure Observation where
  forward : Interval
  coverageLower : ℚ
  inverse : Option Interval
  deriving DecidableEq

def ordered (band : Interval) : Prop := band.lower ≤ band.upper

instance (band : Interval) : Decidable (ordered band) := by
  unfold ordered
  infer_instance

def width (band : Interval) : ℚ := band.upper - band.lower

def isProbability (value : ℚ) : Prop := 0 ≤ value ∧ value ≤ 1

instance (value : ℚ) : Decidable (isProbability value) := by
  unfold isProbability
  infer_instance

def Criterion.Valid (criterion : Criterion) : Prop :=
  isProbability criterion.minimumCoverage ∧
    0 ≤ criterion.maximumForwardWidth ∧ isProbability criterion.maximumInverseWidth

instance (criterion : Criterion) : Decidable criterion.Valid := by
  unfold Criterion.Valid
  infer_instance

def Observation.Valid (result : Observation) : Prop :=
  ordered result.forward ∧ isProbability result.coverageLower ∧
    match result.inverse with
    | none => True
    | some band => ordered band ∧ 0 ≤ band.lower ∧ band.upper ≤ 1

instance (result : Observation) : Decidable result.Valid := by
  unfold Observation.Valid
  cases result.inverse <;> infer_instance

inductive Assessment
  | met
  | adverse
  | unresolved
  deriving DecidableEq, Repr

structure Decisions where
  coverage : Assessment
  forwardPrecision : Assessment
  inversePrecision : Assessment
  deriving DecidableEq, Repr

def Decisions.Useful (result : Decisions) : Prop :=
  result.coverage = .met ∧ result.forwardPrecision = .met ∧ result.inversePrecision = .met

instance (result : Decisions) : Decidable result.Useful := by
  unfold Decisions.Useful
  infer_instance

private def compareBound (passes : Prop) [Decidable passes] : Assessment :=
  if passes then .met else .adverse

def evaluate (criterion : Criterion) (observed : Observation) : Decisions where
  coverage := compareBound (criterion.minimumCoverage ≤ observed.coverageLower)
  forwardPrecision := compareBound (width observed.forward ≤ criterion.maximumForwardWidth)
  inversePrecision := match observed.inverse with
    | none => .unresolved
    | some band => compareBound (width band ≤ criterion.maximumInverseWidth)

private theorem compareBound_met (passes : Prop) [Decidable passes] :
    compareBound passes = .met ↔ passes := by
  by_cases h : passes <;> simp [compareBound, h]

theorem evaluate_useful_iff (criterion : Criterion) (observed : Observation) :
    (evaluate criterion observed).Useful ↔
      criterion.minimumCoverage ≤ observed.coverageLower ∧
      width observed.forward ≤ criterion.maximumForwardWidth ∧
      ∃ posterior, observed.inverse = some posterior ∧ width posterior ≤ criterion.maximumInverseWidth := by
  cases hi : observed.inverse <;> simp [Decisions.Useful, evaluate, hi, compareBound_met]

theorem evaluate_inverse_met_iff (criterion : Criterion) (observed : Observation) :
    (evaluate criterion observed).inversePrecision = .met ↔
      ∃ posterior, observed.inverse = some posterior ∧ width posterior ≤ criterion.maximumInverseWidth := by
  cases hi : observed.inverse <;> simp [evaluate, hi, compareBound_met]

theorem evaluate_inverse_unresolved_iff (criterion : Criterion) (observed : Observation) :
    (evaluate criterion observed).inversePrecision = .unresolved ↔ observed.inverse = none := by
  cases hi : observed.inverse with
  | none => simp [evaluate, hi]
  | some band =>
    by_cases hw : width band ≤ criterion.maximumInverseWidth <;> simp [evaluate, hi, compareBound, hw]

theorem evaluate_forward_adverse_iff (criterion : Criterion) (observed : Observation) :
    (evaluate criterion observed).forwardPrecision = .adverse ↔
      criterion.maximumForwardWidth < width observed.forward := by
  by_cases hw : width observed.forward ≤ criterion.maximumForwardWidth
  · exact iff_of_false (by simp [evaluate, compareBound, hw]) (not_lt.mpr hw)
  · exact iff_of_true (by simp [evaluate, compareBound, hw]) (lt_of_not_ge hw)

#print axioms evaluate_useful_iff
#print axioms evaluate_inverse_unresolved_iff
#print axioms evaluate_forward_adverse_iff

end GeoLean.UQ.PilotUncertaintyUtility
