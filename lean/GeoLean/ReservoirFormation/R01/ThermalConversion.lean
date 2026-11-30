import GeoLean.ReservoirFormation.R01.MaturityComparison
import GeoLean.ReservoirFormation.R01.ThermalRateOutward

/-! Monotone conversion and the admitted affine observation operator.
The physical premises are a nonnegative dose, nonnegative initial mass,
and the independently adopted observation residual and support. -/
namespace GeoLean.ReservoirFormation.R01.ThermalConversion

open GeoLean.ReservoirFormation.R01.MaturityComparison (Band)
open GeoLean.ReservoirFormation.R01.ThermalRateOutward (survival survival_sound)

def converted (dose : Band) : Band :=
  ⟨1 - (survival dose.lower).2, 1 - (survival dose.upper).1⟩

def complement (band : Band) : Band := ⟨1 - band.upper, 1 - band.lower⟩

def potential (mass fraction : Band) : Band :=
  ⟨mass.lower * fraction.lower, mass.upper * fraction.upper⟩

structure Operator where
  intercept : ℚ
  slope : ℚ
  residual : ℚ
  fraction : Bool
  deriving Repr

noncomputable def Operator.agrees (op : Operator) (transformed observed : ℝ) : Prop :=
  0 ≤ observed ∧ (op.fraction = true → observed ≤ 1) ∧
  (op.intercept : ℝ) + op.slope * transformed - op.residual ≤ observed ∧
  observed ≤ (op.intercept : ℝ) + op.slope * transformed + op.residual

def index (op : Operator) (band : Band) : Band :=
  let high := op.intercept + op.slope * band.upper + op.residual
  ⟨max 0 (op.intercept + op.slope * band.lower - op.residual),
    if op.fraction then min 1 high else high⟩

theorem converted_fraction_sound {dose : Band} {total : ℝ}
    (nonnegative : 0 ≤ dose.lower) (admitted : dose.contains total) :
    (converted dose).contains (1 - Real.exp (-total)) := by
  have lo : (dose.lower : ℝ) ≤ total := admitted.1
  have hi : total ≤ (dose.upper : ℝ) := admitted.2
  have ordered : dose.lower ≤ dose.upper := by exact_mod_cast lo.trans hi
  have lower := survival_sound dose.lower nonnegative
  have upper := survival_sound dose.upper (nonnegative.trans ordered)
  have expLower : Real.exp (-total) ≤ Real.exp (-(dose.lower : ℝ)) :=
    Real.exp_le_exp.mpr (neg_le_neg lo)
  have expUpper : Real.exp (-(dose.upper : ℝ)) ≤ Real.exp (-total) :=
    Real.exp_le_exp.mpr (neg_le_neg hi)
  simp only [Band.contains, converted, Rat.cast_sub, Rat.cast_one]
  exact ⟨sub_le_sub_left (expLower.trans lower.2.2) 1, sub_le_sub_left (upper.2.1.trans expUpper) 1⟩

theorem complement_sound {band : Band} {value : ℝ} (checked : band.contains value) :
    (complement band).contains (1 - value) := by
  simp only [Band.contains, complement, Rat.cast_sub, Rat.cast_one]
  exact ⟨sub_le_sub_left checked.2 1, sub_le_sub_left checked.1 1⟩

theorem potential_sound {mass fraction : Band} {initial value : ℝ}
    (massNonnegative : 0 ≤ mass.lower) (valueNonnegative : 0 ≤ value)
    (massBound : mass.contains initial) (valueBound : fraction.contains value) :
    (potential mass fraction).contains (initial * value) := by
  have low : 0 ≤ (mass.lower : ℝ) := by exact_mod_cast massNonnegative
  have high : 0 ≤ (mass.upper : ℝ) := low.trans (massBound.1.trans massBound.2)
  simp only [Band.contains, potential, Rat.cast_mul]
  exact ⟨(mul_le_mul_of_nonneg_left valueBound.1 low).trans
      (mul_le_mul_of_nonneg_right massBound.1 valueNonnegative),
    (mul_le_mul_of_nonneg_right massBound.2 valueNonnegative).trans
      (mul_le_mul_of_nonneg_left valueBound.2 high)⟩

theorem observed_index_sound {op : Operator} {fraction : Band} {transformed observed : ℝ}
    (slope : 0 ≤ op.slope) (bound : fraction.contains transformed) (measured : op.agrees transformed observed) :
    (index op fraction).contains observed := by
  have slopeReal : 0 ≤ (op.slope : ℝ) := by exact_mod_cast slope
  have lo := (mul_le_mul_of_nonneg_left bound.1 slopeReal)
  have hi := (mul_le_mul_of_nonneg_left bound.2 slopeReal)
  have left : (op.intercept : ℝ) + op.slope * fraction.lower - op.residual ≤ observed := by
    linarith [measured.2.2.1]
  have right : observed ≤ (op.intercept : ℝ) + op.slope * fraction.upper + op.residual := by
    linarith [measured.2.2.2]
  by_cases bounded : op.fraction = true
  · simpa [Band.contains, index, bounded, Rat.cast_max, Rat.cast_min] using
      And.intro (max_le measured.1 left) (le_min (measured.2.1 bounded) right)
  · simpa [Band.contains, index, bounded, Rat.cast_max] using And.intro (max_le measured.1 left) right

structure Projection where
  convertedFraction : Band
  unconvertedFraction : Band
  convertedPotential : Band
  remainingPotential : Band
  observedIndex : Band

def project (mass : Band) (op : Operator) (dose : Band) : Projection :=
  let convertedFraction := converted dose
  let unconvertedFraction := complement convertedFraction
  ⟨convertedFraction, unconvertedFraction, potential mass convertedFraction,
    potential mass unconvertedFraction, index op convertedFraction⟩

theorem projection_sound {mass dose : Band} {op : Operator} {initial total observed : ℝ}
    (nonnegativeDose : 0 ≤ dose.lower) (doseBound : dose.contains total)
    (nonnegativeMass : 0 ≤ mass.lower) (massBound : mass.contains initial)
    (slope : 0 ≤ op.slope) (measured : op.agrees (1 - Real.exp (-total)) observed) :
    let p := project mass op dose
    p.convertedFraction.contains (1 - Real.exp (-total)) ∧
    p.unconvertedFraction.contains (Real.exp (-total)) ∧
    p.convertedPotential.contains (initial * (1 - Real.exp (-total))) ∧
    p.remainingPotential.contains (initial * Real.exp (-total)) ∧
    p.observedIndex.contains observed := by
  have convertedBound := converted_fraction_sound nonnegativeDose doseBound
  have remains := complement_sound convertedBound
  have unconverted : (complement (converted dose)).contains (Real.exp (-total)) := by
    simpa only [sub_sub_cancel] using remains
  have doseNonnegative : 0 ≤ total := (by exact_mod_cast nonnegativeDose : (0 : ℝ) ≤ dose.lower).trans doseBound.1
  have convertedNonnegative : 0 ≤ 1 - Real.exp (-total) := by
    rw [sub_nonneg, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (neg_nonpos.mpr doseNonnegative)
  exact ⟨convertedBound, unconverted,
    potential_sound nonnegativeMass convertedNonnegative massBound convertedBound,
    potential_sound nonnegativeMass (Real.exp_nonneg _) massBound unconverted,
    observed_index_sound slope convertedBound measured⟩

#print axioms converted_fraction_sound
#print axioms observed_index_sound
#print axioms projection_sound

end GeoLean.ReservoirFormation.R01.ThermalConversion
