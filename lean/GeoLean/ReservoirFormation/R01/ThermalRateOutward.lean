import GeoLean.ReservoirFormation.R01.ThermalRate
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Rat.Floor

/-! The production Arrhenius enclosure: reciprocal Taylor bounds, adaptive
binary range reduction, outward rounding on the 192-bit grid, and saturation.
The selected model law and the original artifact measurement remain premises. -/
namespace GeoLean.ReservoirFormation.R01.ThermalRateOutward

open scoped BigOperators
open GeoLean.Statistics.PoissonCountBounds (expNegativeBand expNegativeBand_sound partialExp)
open GeoLean.ReservoirFormation.R01.ThermalRate (Stage)

abbrev Band := ℚ × ℚ

def encloses (band : Band) (value : ℝ) : Prop :=
  0 ≤ (band.1 : ℝ) ∧ (band.1 : ℝ) ≤ value ∧ value ≤ (band.2 : ℝ)

private def grid : ℚ := 2 ^ (192 : Nat)

private theorem grid_positive : 0 < grid := by unfold grid; positivity

private def outward (band : Band) : Band :=
  (max 0 ((Int.floor (band.1 * grid) : ℚ) / grid), (Int.ceil (band.2 * grid) : ℚ) / grid)

private theorem outward_sound {band : Band} {value : ℝ} (before : encloses band value) :
    encloses (outward band) value := by
  have lo : (Int.floor (band.1 * grid) : ℚ) / grid ≤ band.1 :=
    (div_le_iff₀ grid_positive).2 (Int.floor_le _)
  have hi : band.2 ≤ (Int.ceil (band.2 * grid) : ℚ) / grid :=
    (le_div_iff₀ grid_positive).2 (Int.le_ceil _)
  have lower : (((Int.floor (band.1 * grid) : ℚ) / grid : ℚ) : ℝ) ≤ value :=
    (by exact_mod_cast lo : _ ≤ (band.1 : ℝ)).trans before.2.1
  have upper : value ≤ (((Int.ceil (band.2 * grid) : ℚ) / grid : ℚ) : ℝ) :=
    before.2.2.trans (by exact_mod_cast hi)
  simp only [encloses, outward, Rat.cast_max, Rat.cast_zero]
  exact ⟨le_max_left _ _, max_le (before.1.trans before.2.1) lower, upper⟩

private theorem series_positive (z : ℚ) (nonnegative : 0 ≤ z) : 0 < partialExp 33 z := by
  have leading : (1 : ℚ) ≤ partialExp 33 z := by
    unfold partialExp
    have terms (k : ℕ) (_ : k ∈ Finset.range 33) : 0 ≤ z ^ k / (k.factorial : ℚ) := by positivity
    calc
      (1 : ℚ) = z ^ (0 : Nat) / ((0 : Nat).factorial : ℚ) := by norm_num
      _ ≤ ∑ k ∈ Finset.range 33, z ^ k / (k.factorial : ℚ) :=
        Finset.single_le_sum terms (by decide : 0 ∈ Finset.range 33)
  exact zero_lt_one.trans_le leading

private theorem small_sound (z : ℚ) (nonnegative : 0 ≤ z) (small : z ≤ 1) :
    encloses (outward (expNegativeBand z)) (Real.exp (-(z : ℝ))) := by
  have ratio : z / 34 < 1 := by linarith
  have bounds := expNegativeBand_sound z nonnegative ratio (series_positive z nonnegative)
  have lo : 0 ≤ (expNegativeBand z).1 := by
    unfold expNegativeBand GeoLean.Nonlinear.rationalExpUpper
    exact one_div_nonneg.mpr (add_nonneg (Finset.sum_nonneg fun k _ => by positivity)
      (div_nonneg (by positivity) (by linarith)))
  exact outward_sound ⟨by exact_mod_cast lo, bounds⟩

private def square (band : Band) : Band := outward (band.1 ^ 2, band.2 ^ 2)

private theorem square_sound {band : Band} {value : ℝ} (before : encloses band value) :
    encloses (square band) (value ^ 2) := by
  apply outward_sound
  have nonnegative := before.1.trans before.2.1
  simpa [encloses] using And.intro (sq_nonneg (band.1 : ℝ))
    (And.intro (pow_le_pow_left₀ before.1 before.2.1 2) (pow_le_pow_left₀ nonnegative before.2.2 2))

/-- Fuel eight suffices for every non-saturated production argument. -/
private def scaled : Nat → ℚ → Band
  | 0, z => outward (expNegativeBand z)
  | n + 1, z =>
      if z ≤ 1 then outward (expNegativeBand z) else square (scaled n (z / 2))

private theorem scaled_sound (fuel : Nat) (z : ℚ) (nonnegative : 0 ≤ z) (bounded : z ≤ 2 ^ fuel) :
    encloses (scaled fuel z) (Real.exp (-(z : ℝ))) := by
  induction fuel generalizing z with
  | zero => exact small_sound z nonnegative (by simpa using bounded)
  | succ n ih =>
    by_cases modest : z ≤ 1
    · simpa [scaled, modest] using small_sound z nonnegative modest
    · have nextBounded : z / 2 ≤ (2 : ℚ) ^ n := by
        rw [pow_succ] at bounded
        exact (div_le_iff₀ (by norm_num)).2 bounded
      have halves := square_sound (ih (z / 2) (by positivity) nextBounded)
      have doubled : Real.exp (-((z / 2 : ℚ) : ℝ)) ^ (2 : Nat) = Real.exp (-(z : ℝ)) := by
        rw [← Real.exp_nat_mul]
        push_cast
        congr 1
        ring
      rw [doubled] at halves
      simpa [scaled, modest] using halves

private theorem saturated_sound (z : ℚ) (atLeast : 192 ≤ z) :
    encloses (0, 1 / grid) (Real.exp (-(z : ℝ))) := by
  have expOne : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have expLarge : (2 : ℝ) ^ (192 : Nat) ≤ Real.exp 192 := by
    have powers := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) expOne 192
    rw [← Real.exp_nat_mul] at powers
    simpa only [Nat.cast_ofNat, mul_one] using powers
  have argument : (192 : ℝ) ≤ (z : ℝ) := by exact_mod_cast atLeast
  have lower : (2 : ℝ) ^ (192 : Nat) ≤ Real.exp (z : ℝ) :=
    expLarge.trans (Real.exp_le_exp.mpr argument)
  have upper := one_div_le_one_div_of_le (show (0 : ℝ) < 2 ^ (192 : Nat) by positivity) lower
  refine ⟨by simp, by simpa using (Real.exp_nonneg (-(z : ℝ))), ?_⟩
  simpa [grid, Real.exp_neg, one_div] using upper

def survival (z : ℚ) : Band :=
  if z = 0 then (1, 1) else if 192 ≤ z then (0, 1 / grid) else scaled 8 z

theorem survival_sound (z : ℚ) (nonnegative : 0 ≤ z) :
    encloses (survival z) (Real.exp (-(z : ℝ))) := by
  by_cases zero : z = 0
  · subst z
    norm_num [survival, encloses]
  by_cases saturated : 192 ≤ z
  · simpa [survival, zero, saturated] using saturated_sound z saturated
  · have bound : z ≤ (2 : ℚ) ^ (8 : Nat) := by
      have strict := lt_of_not_ge saturated
      norm_num
      linarith
    simpa [survival, zero, saturated] using scaled_sound 8 z nonnegative bound

def Physical (stage : Stage) : Prop :=
  0 < stage.frequency ∧ 0 < stage.activation ∧ 0 ≤ stage.burial ∧ 0 < stage.surface ∧ 0 ≤ stage.gradient

instance (stage : Stage) : Decidable (Physical stage) := inferInstanceAs (Decidable (_ ∧ _))

def rateBand (stage : Stage) : Band :=
  let band := survival stage.exponent
  (stage.frequency * band.1, stage.frequency * band.2)

theorem rate_band_sound (stage : Stage) (physical : Physical stage) : encloses (rateBand stage) stage.rate := by
  obtain ⟨frequency, activation, burial, surface, gradient⟩ := physical
  have temperature : 0 < stage.temperature := add_pos_of_pos_of_nonneg surface (mul_nonneg gradient burial)
  have argument : 0 ≤ stage.exponent := div_nonneg activation.le temperature.le
  have bounds := survival_sound stage.exponent argument
  have f : 0 ≤ (stage.frequency : ℝ) := by exact_mod_cast frequency.le
  simp only [encloses, rateBand, Stage.rate, Rat.cast_mul]
  exact ⟨mul_nonneg f bounds.1, mul_le_mul_of_nonneg_left bounds.2.1 f, mul_le_mul_of_nonneg_left bounds.2.2 f⟩

def checkRate (stage : Stage) (reported : Band) : Bool :=
  let enclosed := rateBand stage
  decide (Physical stage ∧ 0 ≤ reported.1 ∧ reported.1 ≤ enclosed.1 ∧ enclosed.2 ≤ reported.2)

theorem checked_rate_sound {stage : Stage} {reported : Band} (checked : checkRate stage reported = true) :
    encloses reported stage.rate := by
  obtain ⟨physical, nonnegative, lo, hi⟩ := of_decide_eq_true checked
  have bounded := rate_band_sound stage physical
  exact ⟨by exact_mod_cast nonnegative,
    (by exact_mod_cast lo : (reported.1 : ℝ) ≤ ((rateBand stage).1 : ℝ)).trans bounded.2.1,
    bounded.2.2.trans (by exact_mod_cast hi)⟩

#print axioms survival_sound
#print axioms rate_band_sound
#print axioms checked_rate_sound

end GeoLean.ReservoirFormation.R01.ThermalRateOutward
