import Mathlib.Tactic

namespace GeoLean.Numerics.OutburstLead

theorem release_bound {total invert fraction : ℚ} (hi : invert ≤ total)
    (lo : 0 ≤ fraction) (hf : fraction ≤ 1) :
    0 ≤ fraction*(total-invert) ∧ invert ≤ total-fraction*(total-invert) := by
  have h := sub_nonneg.mpr hi
  exact ⟨mul_nonneg lo h, by linarith [mul_le_of_le_one_left h hf]⟩

theorem reach (opening release drained lost : ℚ) :
    opening+release = (opening-drained+release)+lost+(drained-lost) := by ring

theorem debris (bed stock picked moved settled : ℚ) :
    bed + stock = (bed-picked+settled) + (stock-moved+picked) + (moved-settled) := by ring

theorem bounds {quiet onset detected early received late : ℚ}
    (a : quiet < onset) (b : onset ≤ detected)
    (c : early ≤ received) (d : received ≤ late) :
    quiet-late < onset-received ∧ onset-received ≤ detected-early := by
  constructor <;> linarith

theorem undecided :
    (480 : ℚ) < 600 ∧ (600 : ℚ) ≤ 1150 ∧
    (600 - 250 : ℚ) < 400 ∧ 400 ≤ (1150 - 180 : ℚ) := by norm_num

theorem overbank :
    (100 * 1 + (100+100) * (221/200-1) : ℚ) = 110+11 := by norm_num

end GeoLean.Numerics.OutburstLead
