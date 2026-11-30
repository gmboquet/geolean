import GeoLean.Statistics.PoissonCountBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Floor

/-! An outward, rational enclosure of the exponential for the OneStrata
observed fusion check. All squarings use a fixed dyadic grid. -/
namespace GeoLean.OneStrata.R01.FusionExponential
open scoped BigOperators
open GeoLean.Statistics.PoissonCountBounds (expNegativeBand expNegativeBand_sound partialExp)

structure Band where
  lower : ℚ
  upper : ℚ
  deriving DecidableEq, Repr

def Encloses (band : Band) (value : ℝ) : Prop :=
  0 ≤ (band.lower : ℝ) ∧ (band.lower : ℝ) ≤ value ∧ value ≤ (band.upper : ℝ)

private def lattice : ℚ := 2 ^ (512 : Nat)

private def outward (band : Band) : Band :=
  ⟨max 0 ((Int.floor (band.lower * lattice) : ℚ) / lattice),
    (Int.ceil (band.upper * lattice) : ℚ) / lattice⟩

private theorem outward_sound (band : Band) (value : ℝ) (held : Encloses band value) :
    Encloses (outward band) value := by
  have positive : 0 < lattice := by norm_num [lattice]
  have lo : (Int.floor (band.lower * lattice) : ℚ) / lattice ≤ band.lower :=
    (div_le_iff₀ positive).2 (Int.floor_le _)
  have hi : band.upper ≤ (Int.ceil (band.upper * lattice) : ℚ) / lattice :=
    (le_div_iff₀ positive).2 (Int.le_ceil _)
  have lo' : (((Int.floor (band.lower * lattice) : ℚ) / lattice : ℚ) : ℝ) ≤ (band.lower : ℝ) := by
    exact_mod_cast lo
  have hi' : (band.upper : ℝ) ≤ (((Int.ceil (band.upper * lattice) : ℚ) / lattice : ℚ) : ℝ) := by
    exact_mod_cast hi
  simp only [Encloses, outward, Rat.cast_max, Rat.cast_zero]
  exact ⟨le_max_left _ _, max_le (held.1.trans held.2.1) (lo'.trans held.2.1), held.2.2.trans hi'⟩

private theorem partial_positive (x : ℚ) (nonnegative : 0 ≤ x) : 0 < partialExp 33 x := by
  have leading : (1 : ℚ) ≤ partialExp 33 x := by
    unfold partialExp
    have terms (k : ℕ) (_ : k ∈ Finset.range 33) : 0 ≤ x ^ k / (k.factorial : ℚ) := by positivity
    calc
      (1 : ℚ) = x ^ (0 : Nat) / ((0 : Nat).factorial : ℚ) := by norm_num
      _ ≤ ∑ k ∈ Finset.range 33, x ^ k / (k.factorial : ℚ) :=
        Finset.single_le_sum terms (by decide : 0 ∈ Finset.range 33)
  exact zero_lt_one.trans_le leading

private def small (rate : ℚ) : Band :=
  ⟨(expNegativeBand rate).1, (expNegativeBand rate).2⟩

private theorem small_sound (rate : ℚ) (nonnegative : 0 ≤ rate) (smallRate : rate ≤ 1) :
    Encloses (small rate) (Real.exp (-(rate : ℝ))) := by
  have ratio : rate / 34 < 1 := by linarith
  have bounds := expNegativeBand_sound rate nonnegative ratio (partial_positive rate nonnegative)
  have lo : 0 ≤ (expNegativeBand rate).1 := by
    unfold expNegativeBand GeoLean.Nonlinear.rationalExpUpper
    exact one_div_nonneg.mpr (add_nonneg (Finset.sum_nonneg fun k _ => by positivity)
      (div_nonneg (by positivity) (by linarith)))
  exact ⟨by exact_mod_cast lo, bounds⟩

private def square (band : Band) : Band :=
  outward ⟨band.lower ^ 2, band.upper ^ 2⟩

private theorem square_sound (band : Band) (value : ℝ) (held : Encloses band value) :
    Encloses (square band) (value ^ 2) := by
  apply outward_sound
  have valueNonnegative := held.1.trans held.2.1
  simpa [Encloses] using And.intro (sq_nonneg (band.lower : ℝ))
    (And.intro (pow_le_pow_left₀ held.1 held.2.1 2) (pow_le_pow_left₀ valueNonnegative held.2.2 2))

private def repeatSquare : Nat → Band → Band
  | 0, band => band
  | n + 1, band => square (repeatSquare n band)

private theorem repeatSquare_sound (n : Nat) (band : Band) (value : ℝ) (held : Encloses band value) :
    Encloses (repeatSquare n band) (value ^ ((2 : Nat) ^ n)) := by
  induction n with
  | zero => simpa [repeatSquare] using held
  | succ n ih =>
    have power : value ^ ((2 : Nat) ^ (n + 1)) = (value ^ ((2 : Nat) ^ n)) ^ (2 : Nat) := by
      rw [pow_succ, pow_mul]
    rw [power]
    exact square_sound _ _ ih

private def supportedNegative (rate : ℚ) : Band :=
  if rate = 0 then ⟨1, 1⟩ else repeatSquare 8 (outward (small (rate / 256)))

private theorem supportedNegative_sound (rate : ℚ) (nonnegative : 0 ≤ rate) (bounded : rate ≤ 256) :
    Encloses (supportedNegative rate) (Real.exp (-(rate : ℝ))) := by
  by_cases zero : rate = 0
  · subst rate
    norm_num [supportedNegative, Encloses]
  · have scaled : 0 ≤ rate / 256 := by positivity
    have modest : rate / 256 ≤ 1 := by linarith
    have lifted := repeatSquare_sound 8 _ _ (outward_sound _ _ (small_sound (rate / 256) scaled modest))
    have powered : (Real.exp (-((rate / 256 : ℚ) : ℝ))) ^ ((2 : Nat) ^ 8) = Real.exp (-(rate : ℝ)) := by
      rw [← Real.exp_nat_mul]
      push_cast
      congr 1
      ring
    rw [powered] at lifted
    simpa only [supportedNegative, if_neg zero] using lifted

/-- Tiny positive arguments can occur when a log tolerance straddles zero.
Their reciprocal bounds need no repeated squaring. -/
def expBand (value : ℚ) : Option Band := do
  if value ≤ 0 then
    guard (-value ≤ 256)
    return supportedNegative (-value)
  else
    guard (value ≤ 1)
    let bounds := small value
    guard (0 < bounds.lower)
    return ⟨1 / bounds.upper, 1 / bounds.lower⟩

theorem expBand_sound {value : ℚ} {band : Band} (checked : expBand value = some band) :
    Encloses band (Real.exp (value : ℝ)) := by
  unfold expBand at checked
  split at checked
  · rename_i nonpositive
    obtain ⟨_, admissible, actual⟩ := Option.bind_eq_some_iff.mp checked
    have bounded := (Option.guard_eq_some' ()).mp admissible
    cases Option.some.inj actual
    simpa only [Rat.cast_neg, neg_neg] using supportedNegative_sound (-value) (neg_nonneg.mpr nonpositive) bounded
  · rename_i positive
    obtain ⟨_, range, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, positiveLower, actual⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj actual
    have bounds := small_sound value (le_of_lt (lt_of_not_ge positive)) ((Option.guard_eq_some' ()).mp range)
    have lo : 0 < ((small value).lower : ℝ) := by exact_mod_cast (Option.guard_eq_some' ()).mp positiveLower
    have hi : 0 < ((small value).upper : ℝ) := (Real.exp_pos _).trans_le bounds.2.2
    have positiveExp := Real.exp_pos (-(value : ℝ))
    rw [← neg_neg (value : ℝ), Real.exp_neg]
    have lowerPos : 0 ≤ 1 / (small value).upper := one_div_nonneg.mpr (by exact_mod_cast hi.le)
    exact ⟨by exact_mod_cast lowerPos,
      by simpa [one_div] using one_div_le_one_div_of_le positiveExp bounds.2.2,
      by simpa [one_div] using one_div_le_one_div_of_le lo bounds.2.1⟩

#print axioms expBand_sound

end GeoLean.OneStrata.R01.FusionExponential
