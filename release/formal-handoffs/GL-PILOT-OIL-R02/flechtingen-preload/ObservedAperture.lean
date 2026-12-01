import GeoLean.Proof.OneStrataDecimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace GeoLean.Oil.R02.FlechtingenPreload

open GeoLean.Proof.OneStrataDecimal (decimalText?)

def lowOriginal : String := include_str "aperture-low.txt"
def highOriginal : String := include_str "aperture-high.txt"
def closureOriginal : String := include_str "closure-maximum.txt"

theorem decode_low : decimalText? lowOriginal = some (587 / 12500) := by decide +kernel
theorem decode_high : decimalText? highOriginal = some (1120051 / 1000000) := by decide +kernel
theorem decode_closure : decimalText? closureOriginal = some (295982903 / 1000000000) := by decide +kernel

/-- Each token represents a different point of the original unloaded scan.
    At the nominal two-face 6 μm vertical allowance, the points cannot share
    one uniform aperture. This statement does not assume a loaded aperture. -/
theorem incompatible_uniform_geometry (aperture : ℚ) :
    ¬ (|((decimalText? lowOriginal).getD 0) - aperture| ≤ 6 / 1000 ∧
       |((decimalText? highOriginal).getD 0) - aperture| ≤ 6 / 1000) := by
  rw [decode_low, decode_high]
  intro h
  have h₁ := (abs_le.mp h.1).1
  have h₂ := (abs_le.mp h.2).2
  change -(6 / 1000 : ℚ) ≤ 587 / 12500 - aperture at h₁
  change 1120051 / 1000000 - aperture ≤ (6 / 1000 : ℚ) at h₂
  linarith

/-- Under the publisher's uniform vertical interpenetration approximation,
    applying any nonnegative closure up to the original trace maximum still
    cannot give these two points one aperture within the nominal allowance. -/
theorem incompatible_uniform_geometry_after_closure (aperture closure : ℚ)
    (bounds : 0 ≤ closure ∧ closure ≤ (decimalText? closureOriginal).getD 0) :
    ¬ (|max 0 (((decimalText? lowOriginal).getD 0) - closure) - aperture| ≤ 6 / 1000 ∧
       |max 0 (((decimalText? highOriginal).getD 0) - closure) - aperture| ≤ 6 / 1000) := by
  rw [decode_closure] at bounds
  rw [decode_low, decode_high]
  intro h
  obtain ⟨nonnegative, maximum⟩ := bounds
  change closure ≤ (295982903 / 1000000000 : ℚ) at maximum
  have lowBound : max 0 (587 / 12500 - closure) ≤ (587 / 12500 : ℚ) := by
    exact max_le (by norm_num) (by linarith)
  have highBound : 0 ≤ (1120051 / 1000000 : ℚ) - closure := by linarith
  have lo := (abs_le.mp h.1).1
  have hi := (abs_le.mp h.2).2
  change -(6 / 1000 : ℚ) ≤ max 0 (587 / 12500 - closure) - aperture at lo
  change max 0 (1120051 / 1000000 - closure) - aperture ≤ (6 / 1000 : ℚ) at hi
  rw [max_eq_right highBound] at hi
  linarith

#print axioms decode_low
#print axioms decode_high
#print axioms decode_closure
#print axioms incompatible_uniform_geometry
#print axioms incompatible_uniform_geometry_after_closure

end GeoLean.Oil.R02.FlechtingenPreload
