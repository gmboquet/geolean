import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

/-! Exact conditional range of a transported stock under a rectangular
enclosure for the reference, model outputs and declared mechanism shifts. -/
namespace GeoLean.Validation.StructuralStockTransport

structure Band where
  lower : ℚ
  upper : ℚ
  ordered : lower ≤ upper

def Band.Holds (band : Band) (value : ℝ) : Prop :=
  (band.lower : ℝ) ≤ value ∧ value ≤ (band.upper : ℝ)

def Band.plus (first second : Band) : Band :=
  ⟨first.lower + second.lower, first.upper + second.upper, add_le_add first.ordered second.ordered⟩

def Band.negate (band : Band) : Band := ⟨-band.upper, -band.lower, neg_le_neg band.ordered⟩

theorem Band.holds_plus_iff (first second : Band) (value : ℝ) :
    (first.plus second).Holds value ↔
      ∃ a b : ℝ, first.Holds a ∧ second.Holds b ∧ value = a + b := by
  have fOrder : (first.lower : ℝ) ≤ first.upper := by exact_mod_cast first.ordered
  have sOrder : (second.lower : ℝ) ≤ second.upper := by exact_mod_cast second.ordered
  simp only [Band.Holds, Band.plus, Rat.cast_add]
  constructor
  · intro fits
    let a := max (first.lower : ℝ) (value - (second.upper : ℝ))
    have aLow : (first.lower : ℝ) ≤ a := le_max_left _ _
    have aHigh : a ≤ (first.upper : ℝ) := max_le fOrder (by linarith only [fits.2])
    have bLow : (second.lower : ℝ) ≤ value - a := by
      have le : a ≤ value - (second.lower : ℝ) := max_le (by linarith only [fits.1]) (by linarith only [sOrder])
      linarith only [le]
    have bHigh : value - a ≤ (second.upper : ℝ) := by
      have le : value - (second.upper : ℝ) ≤ a := le_max_right _ _
      linarith only [le]
    exact ⟨a, value - a, ⟨aLow, aHigh⟩, ⟨bLow, bHigh⟩, by linarith⟩
  · rintro ⟨a, b, left, right, rfl⟩
    exact ⟨add_le_add left.1 right.1, add_le_add left.2 right.2⟩

theorem Band.holds_negate (band : Band) (value : ℝ) : band.negate.Holds (-value) ↔ band.Holds value := by
  simp only [Band.Holds, Band.negate, Rat.cast_neg, neg_le_neg_iff]
  exact and_comm

def combined : List Band → Band
  | [] => ⟨0, 0, le_rfl⟩
  | band :: more => band.plus (combined more)

def MechanismSum : List Band → ℝ → Prop
  | [], total => total = 0
  | band :: more, total => ∃ current rest : ℝ, band.Holds current ∧ MechanismSum more rest ∧ total = current + rest

theorem combined_holds_iff (bands : List Band) (total : ℝ) :
    (combined bands).Holds total ↔ MechanismSum bands total := by
  induction bands generalizing total with
  | nil => simp only [combined, MechanismSum, Band.Holds, Rat.cast_zero, le_antisymm_iff, and_comm]
  | cons first rest ih => simp only [combined, MechanismSum, Band.holds_plus_iff, ih]

def projected (reference calibration intended : Band) (mechanisms : List Band) : Band :=
  (intended.plus (reference.plus calibration.negate)).plus (combined mechanisms)

/-- Every point in the reported interval has a realization under exactly the
rectangular premises. Coupled field constraints can shrink this range. -/
theorem projected_holds_iff (reference calibration intended : Band) (mechanisms : List Band) (value : ℝ) :
    (projected reference calibration intended mechanisms).Holds value ↔
      ∃ observed modelBefore modelAfter delta : ℝ,
        reference.Holds observed ∧ calibration.Holds modelBefore ∧ intended.Holds modelAfter ∧
        MechanismSum mechanisms delta ∧ value = modelAfter + (observed - modelBefore) + delta := by
  simp only [projected, Band.holds_plus_iff, combined_holds_iff]
  constructor
  · rintro ⟨_, delta, ⟨modelAfter, _, after, ⟨observed, negated, obs, before, rfl⟩, rfl⟩, shifts, rfl⟩
    have positiveBefore : calibration.Holds (-negated) := (calibration.holds_negate (-negated)).mp (by simpa using before)
    exact ⟨observed, -negated, modelAfter, delta, obs, positiveBefore, after, shifts, by linarith⟩
  · rintro ⟨observed, modelBefore, modelAfter, delta, obs, before, after, shifts, rfl⟩
    exact ⟨modelAfter + (observed - modelBefore), delta,
      ⟨modelAfter, observed - modelBefore, after,
        ⟨observed, -modelBefore, obs, (calibration.holds_negate modelBefore).mpr before, by linarith⟩, rfl⟩,
      shifts, rfl⟩

/-- Any enclosing report under the same premises must cover both endpoints. -/
theorem width_minimal (reference calibration intended : Band) (mechanisms : List Band) (reported : Band)
    (containsAll : ∀ observed modelBefore modelAfter delta : ℝ,
      reference.Holds observed → calibration.Holds modelBefore → intended.Holds modelAfter →
      MechanismSum mechanisms delta → reported.Holds (modelAfter + (observed - modelBefore) + delta)) :
    (projected reference calibration intended mechanisms).upper -
      (projected reference calibration intended mechanisms).lower ≤ reported.upper - reported.lower := by
  let exactBand := projected reference calibration intended mechanisms
  have ordered : (exactBand.lower : ℝ) ≤ exactBand.upper := by exact_mod_cast exactBand.ordered
  have includes (x : ℝ) (hx : exactBand.Holds x) : reported.Holds x := by
    rcases (projected_holds_iff reference calibration intended mechanisms x).mp hx with
      ⟨observed, before, after, delta, hr, hb, ha, hd, rfl⟩
    exact containsAll observed before after delta hr hb ha hd
  have low := (includes exactBand.lower ⟨le_rfl, ordered⟩).1
  have high := (includes exactBand.upper ⟨ordered, le_rfl⟩).2
  exact sub_le_sub (by exact_mod_cast high) (by exact_mod_cast low)

#print axioms Band.holds_plus_iff
#print axioms combined_holds_iff
#print axioms projected_holds_iff
#print axioms width_minimal

end GeoLean.Validation.StructuralStockTransport
