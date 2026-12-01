import GeoLean.Proof.OneStrataDecimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GeoLean.OneStrata.R01.OhridFitReference

open GeoLean.Proof.OneStrataDecimal (Value decimalText? decodeBytes)

private def lookup? (fields : List (String × Value)) (key : String) : Option Value :=
  (fields.find? fun entry => entry.1 == key).map Prod.snd

private def text? : Value → Option String
  | .string text => some text
  | _ => none

private def decimalAt? (fields : List (String × Value)) (key : String) : Option ℚ :=
  lookup? fields key >>= text? >>= decimalText?

private def decode (raw : String) : Option Value :=
  -- The exact fit original contains one accented calibration citation.
  -- This numeric projection transliterates that character. It does not
  -- authenticate the citation or use it as a numeric value.
  decodeBytes (raw.toList.map fun c => UInt8.ofNat (if c == 'ä' then 97 else c.toNat))
    { bytes := 8192, nodes := 512, depth := 12, stringChars := 4096 }

structure Control where
  depth : ℚ
  age : ℚ
  radius : ℚ
  deriving DecidableEq

private def control? (raw : Value) (horizon : String) : Option Control := do
  let .object fields := raw | none
  guard ((lookup? fields "horizon" >>= text?) == some horizon)
  return ⟨← decimalAt? fields "depth", ← decimalAt? fields "nominal_age",
    ← decimalAt? fields "reported_two_sigma_radius"⟩

def fitControls? (raw : String) : Option (Control × Control) := do
  let .object fields ← decode raw | none
  guard ((lookup? fields "role" >>= text?) == some "fit-only")
  let .array [top, bottom] ← lookup? fields "controls" | none
  return (← control? top "OH-DP-2010", ← control? bottom "OH-DP-2898")

private def targetAt? (fields : List (String × Value)) (key : String) : Option ℚ := do
  let .object target ← lookup? fields key | none
  decimalAt? target "depth_mcd"

def targetDepths? (raw : String) : Option (ℚ × ℚ) := do
  let .object fields ← decode raw | none
  guard ((lookup? fields "section" >>= text?) == some "ICDP5045-1 (DEEP)")
  return (← targetAt? fields "date_target", ← targetAt? fields "fossil_target")

def fitOriginal : String := include_str "fit-control-observations.json"
def targetOriginal : String := include_str "source-selection.json"

def shallow : Control := ⟨20104900000000001 / 100000000000000, 496 / 1000, 9 / 1000⟩
def deep : Control := ⟨28983 / 100, 7919 / 10000, 19 / 10000⟩
def dateDepth : ℚ := 13346745999999999 / 50000000000000
def fossilDepth : ℚ := 6686 / 25

set_option maxRecDepth 16384 in
theorem fit_originals_decoded : fitControls? fitOriginal = some (shallow, deep) := by
  decide +kernel

theorem target_original_decoded : targetDepths? targetOriginal = some (dateDepth, fossilDepth) := by
  decide +kernel

def weight (depth : ℚ) : ℚ := (depth - shallow.depth) / (deep.depth - shallow.depth)

def interpolate (depth topAge bottomAge : ℚ) : ℚ :=
  (1 - weight depth) * topAge + weight depth * bottomAge

private theorem envelope {depth topAge bottomAge : ℚ}
    (weights : 0 ≤ weight depth ∧ weight depth ≤ 1)
    (top : shallow.age - shallow.radius ≤ topAge ∧ topAge ≤ shallow.age + shallow.radius)
    (bottom : deep.age - deep.radius ≤ bottomAge ∧ bottomAge ≤ deep.age + deep.radius) :
    interpolate depth (shallow.age - shallow.radius) (deep.age - deep.radius) ≤
      interpolate depth topAge bottomAge ∧ interpolate depth topAge bottomAge ≤
      interpolate depth (shallow.age + shallow.radius) (deep.age + deep.radius) := by
  unfold interpolate
  have positive := sub_nonneg.mpr weights.2
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left top.1 positive)
    (mul_le_mul_of_nonneg_left bottom.1 weights.1),
    add_le_add (mul_le_mul_of_nonneg_left top.2 positive)
      (mul_le_mul_of_nonneg_left bottom.2 weights.1)⟩

/-- Under linear interpolation of the original analytical fit bands, both
distinct Lake Ohrid target supports fall strictly inside nominal bin 7. -/
theorem both_targets_one_tenth_ma_cell {topAge bottomAge : ℚ}
    (top : shallow.age - shallow.radius ≤ topAge ∧ topAge ≤ shallow.age + shallow.radius)
    (bottom : deep.age - deep.radius ≤ bottomAge ∧ bottomAge ≤ deep.age + deep.radius) :
    7 / 10 < interpolate dateDepth topAge bottomAge ∧ interpolate dateDepth topAge bottomAge < 8 / 10 ∧
    7 / 10 < interpolate fossilDepth topAge bottomAge ∧ interpolate fossilDepth topAge bottomAge < 8 / 10 := by
  have coversDate := envelope (depth := dateDepth) (by norm_num [weight, dateDepth, shallow, deep]) top bottom
  have coversFossil := envelope (depth := fossilDepth) (by norm_num [weight, fossilDepth, shallow, deep]) top bottom
  refine ⟨lt_of_lt_of_le ?_ coversDate.1, lt_of_le_of_lt coversDate.2 ?_,
    lt_of_lt_of_le ?_ coversFossil.1, lt_of_le_of_lt coversFossil.2 ?_⟩ <;>
    norm_num [interpolate, weight, dateDepth, fossilDepth, shallow, deep]

#print axioms fit_originals_decoded
#print axioms target_original_decoded
#print axioms both_targets_one_tenth_ma_cell

end GeoLean.OneStrata.R01.OhridFitReference
