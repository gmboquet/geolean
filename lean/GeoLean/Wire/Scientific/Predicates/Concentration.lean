import GeoLean.Wire.Scientific.Predicates.ProcedureMeaning

namespace GeoLean.Scientific.Predicates
open GeoLean.Wire GeoLean.Scientific.Objects
open scoped BigOperators

def bernoulliExponent (count : Nat) (lower upper radius : Rat) : Rat :=
  2 * (count : Rat) * radius ^ 2 / (upper - lower) ^ 2

def rationalExponent {entries reference} (p : ProcedureView entries reference) : Rat :=
  bernoulliExponent p.experiment.object.payload.value.count.val
    p.experiment.model.object.payload.value.outputRange.lower.value
    p.experiment.model.object.payload.value.outputRange.upper.value
    p.object.payload.value.radius.value

/-- Equality of the tail argument binds the fixed sample count, width and
radius through their computed exponent. The lower witness must also cover
the declared failure budget. -/
def MeanTailCompatible (count : Nat) (lower upper radius failure argument bound : Rat) : Prop :=
  lower < upper ∧ argument = bernoulliExponent count lower upper radius ∧ 2 / failure ≤ bound

instance (count lower upper radius failure argument bound) :
    Decidable (MeanTailCompatible count lower upper radius failure argument bound) := by
  unfold MeanTailCompatible
  infer_instance

def procedureTailCompatible {entries reference} (p : ProcedureView entries reference) (argument bound : Rat) : Prop :=
  MeanTailCompatible p.experiment.object.payload.value.count.val
    p.experiment.model.object.payload.value.outputRange.lower.value
    p.experiment.model.object.payload.value.outputRange.upper.value
    p.object.payload.value.radius.value p.object.payload.value.failure.value argument bound

instance {entries reference} (p : ProcedureView entries reference) (argument bound : Rat) :
    Decidable (procedureTailCompatible p argument bound) := by
  unfold procedureTailCompatible
  infer_instance

def rationalExpLower (argument : Rat) (degree : Nat) : Rat :=
  ∑ k ∈ Finset.range (degree+1),argument^k / (k.factorial : Rat)

structure TaylorBound (argument : Rat) (degree : Nat) (lower : Rat) : Type where
  degreeBound : degree ≤ 128
  nonnegative : 0 ≤ argument
  bound : lower ≤ rationalExpLower argument degree

/-- Check cheap domain and resource conditions before evaluating the exact sum. -/
def certifyTaylorBound (argument : Rat) (degree : Nat) (lower : Rat) :
    Option (TaylorBound argument degree lower) :=
  if bounded : degree ≤ 128 then
    if nonnegative : 0 ≤ argument then
      if lowerBound : lower ≤ rationalExpLower argument degree then
        some ⟨bounded, nonnegative, lowerBound⟩
      else none
    else none
  else none

/-- Acceptance matches the degree, domain and exact rational bound in the owned profile. -/
theorem certifyTaylorBound_isSome_iff (argument : Rat) (degree : Nat) (lower : Rat) :
    (certifyTaylorBound argument degree lower).isSome = true ↔
      degree ≤ 128 ∧ 0 ≤ argument ∧ lower ≤ rationalExpLower argument degree := by
  by_cases bounded : degree ≤ 128 <;>
    by_cases nonnegative : 0 ≤ argument <;>
    by_cases sufficient : lower ≤ rationalExpLower argument degree <;>
    simp [certifyTaylorBound, bounded, nonnegative, sufficient]

structure ConcentrationCertificate {entries reference} (p : ProcedureView entries reference) where
  degree : Nat
  degreeBound : degree ≤ 128
  width : p.experiment.model.object.payload.value.outputRange.lower.value <
    p.experiment.model.object.payload.value.outputRange.upper.value
  argumentNonnegative : 0 ≤ rationalExponent p
  lower : 2 / p.object.payload.value.failure.value ≤ rationalExpLower (rationalExponent p) degree

/- The degree bound is an explicit conservative execution profile. Passing is
   exact rational evidence, never a library exp approximation or tolerance. -/
def certifyConcentration {entries reference} (p : ProcedureView entries reference)
    (degree : Nat) : Option (ConcentrationCertificate p) :=
  if width : p.experiment.model.object.payload.value.outputRange.lower.value <
      p.experiment.model.object.payload.value.outputRange.upper.value then do
    let tail ← certifyTaylorBound (rationalExponent p) degree (2 / p.object.payload.value.failure.value)
    some ⟨degree, tail.degreeBound, width, tail.nonnegative, tail.bound⟩
  else none

theorem rationalExponent_cast {entries reference} (p : ProcedureView entries reference) :
    ((rationalExponent p : Rat) : ℝ) =
      2 * p.experiment.object.payload.value.count.val * procedureRadius p ^ 2 / (procedureUpper p-procedureLower p)^2 := by
  simp only [rationalExponent,bernoulliExponent,procedureRadius,procedureUpper,procedureLower,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,
    Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast]

theorem rationalExpLower_cast (argument : Rat) (degree : Nat) :
    ((rationalExpLower argument degree : Rat) : ℝ) =
      ∑ k ∈ Finset.range (degree+1),(argument : ℝ)^k / (k.factorial : ℝ) := by
  simp only [rationalExpLower,Rat.cast_sum,Rat.cast_div,Rat.cast_pow,Rat.cast_natCast]

theorem TaylorBound.sound {argument degree lower} (certificate : TaylorBound argument degree lower) :
    (lower : ℝ) ≤ Real.exp (argument : ℝ) :=
  GeoLean.Analysis.taylor_exp_lower_rat argument lower degree certificate.nonnegative certificate.bound

theorem MeanTailCompatible.sound {count lower upper radius failure argument bound degree}
    (compatible : MeanTailCompatible count lower upper radius failure argument bound)
    (witness : TaylorBound argument degree bound) :
    (2 : ℝ) / (failure : ℝ) ≤ Real.exp ((bernoulliExponent count lower upper radius : Rat) : ℝ) := by
  rw [← compatible.2.1]
  have budget : ((2 / failure : Rat) : ℝ) ≤ (bound : ℝ) := by exact_mod_cast compatible.2.2
  rw [Rat.cast_div, Rat.cast_ofNat] at budget
  exact budget.trans witness.sound

theorem concentrationCertificate_sound {entries reference} (p : ProcedureView entries reference)
    (cert : ConcentrationCertificate p) :
    procedureLower p < procedureUpper p ∧
    2 / procedureFailure p ≤ Real.exp
      (2 * p.experiment.object.payload.value.count.val * procedureRadius p ^ 2 / (procedureUpper p-procedureLower p)^2) := by
  have width : procedureLower p < procedureUpper p := by
    unfold procedureLower procedureUpper
    exact_mod_cast cert.width
  refine ⟨width,?_⟩
  have tail : TaylorBound (rationalExponent p) cert.degree (2 / p.object.payload.value.failure.value) :=
    ⟨cert.degreeBound, cert.argumentNonnegative, cert.lower⟩
  simpa only [procedureFailure, rationalExponent_cast, Rat.cast_div, Rat.cast_ofNat] using tail.sound

#print axioms rationalExponent_cast
#print axioms rationalExpLower_cast
#print axioms concentrationCertificate_sound
end GeoLean.Scientific.Predicates
