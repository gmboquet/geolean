import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Tactic

/-!
# Conditional finite-station disturbance composition

These are finite algebraic operations on a declared available-station set.
They do not supply station observations, availability masks, or latitudes.
-/

namespace GeoLean.Geophysics.AvailableStationComposition

open scoped BigOperators

noncomputable section

/-- Arithmetic mean over a finite set.  Results that interpret this as an
available-station average explicitly assume that the set is nonempty. -/
def finiteAverage {ι : Type*} (J : Finset ι) (x : ι → ℝ) : ℝ :=
  (∑ j ∈ J, x j) / (J.card : ℝ)

/-- Prose-level station disturbance: baseline-corrected field minus Sq. -/
def stationDisturbance (deltaH sq : ℝ) : ℝ := deltaH - sq

/-- Station-wise cosine-latitude normalization.  Nonzero cosine hypotheses are
required by the recovery theorem rather than hidden in this definition. -/
def normalizedDisturbance (deltaH sq cosine : ℝ) : ℝ :=
  stationDisturbance deltaH sq / cosine

/-- Normalize each available station separately, then average. -/
def cosineNormalizedAverage {ι : Type*} (J : Finset ι)
    (deltaH sq cosine : ι → ℝ) : ℝ :=
  finiteAverage J (fun j => normalizedDisturbance (deltaH j) (sq j) (cosine j))

/-- A nonzero cosine exactly undoes station-wise normalization. -/
theorem normalizedDisturbance_mul_cosine {deltaH sq cosine : ℝ}
    (hcos : cosine ≠ 0) :
    normalizedDisturbance deltaH sq cosine * cosine = deltaH - sq := by
  rw [normalizedDisturbance, stationDisturbance, div_mul_cancel₀ _ hcos]

/-- Finite averaging distributes over subtraction. -/
theorem finiteAverage_sub {ι : Type*} (J : Finset ι) (x y : ι → ℝ) :
    finiteAverage J (fun j => x j - y j) = finiteAverage J x - finiteAverage J y := by
  rw [finiteAverage, finiteAverage, finiteAverage, Finset.sum_sub_distrib]
  ring

/-- Cosine-normalized station composition is the difference of the two
normalized finite averages, with no assumption about a common Sq or cosine. -/
theorem cosineNormalizedAverage_eq_sub {ι : Type*} (J : Finset ι)
    (deltaH sq cosine : ι → ℝ) :
    cosineNormalizedAverage J deltaH sq cosine =
      finiteAverage J (fun j => deltaH j / cosine j) -
        finiteAverage J (fun j => sq j / cosine j) := by
  have hpoint : (fun j => normalizedDisturbance (deltaH j) (sq j) (cosine j)) =
      (fun j => deltaH j / cosine j - sq j / cosine j) := by
    funext j
    simp only [normalizedDisturbance, stationDisturbance]
    ring
  rw [cosineNormalizedAverage, hpoint, finiteAverage_sub]

/-- On a nonempty available-station set, a common absolute bound on every
normalized disturbance bounds the absolute reconstructed average by the same
value. -/
theorem abs_finiteAverage_le {ι : Type*} {J : Finset ι} {x : ι → ℝ} {B : ℝ}
    (hJ : J.Nonempty) (hx : ∀ j ∈ J, |x j| ≤ B) :
    |finiteAverage J x| ≤ B := by
  have hcardNat : 0 < J.card := Finset.card_pos.mpr hJ
  have hcard : (0 : ℝ) < J.card := by exact_mod_cast hcardNat
  have hsum : |∑ j ∈ J, x j| ≤ (J.card : ℝ) * B := by
    calc
      |∑ j ∈ J, x j| ≤ ∑ j ∈ J, |x j| := by
        simpa only [Real.norm_eq_abs] using norm_sum_le J x
      _ ≤ ∑ _j ∈ J, B := Finset.sum_le_sum hx
      _ = (J.card : ℝ) * B := by simp [mul_comm]
  rw [finiteAverage, abs_div, abs_of_pos hcard]
  exact (div_le_iff₀ hcard).mpr (by simpa [mul_comm] using hsum)

/-- If all latitude cosines are one, cosine normalization changes nothing and
composition is just the available-station disturbance average. -/
theorem cosineNormalizedAverage_of_cosine_one {ι : Type*} (J : Finset ι)
    (deltaH sq : ι → ℝ) :
    cosineNormalizedAverage J deltaH sq (fun _ => 1) =
      finiteAverage J (fun j => stationDisturbance (deltaH j) (sq j)) := by
  simp [cosineNormalizedAverage, normalizedDisturbance]

end

end GeoLean.Geophysics.AvailableStationComposition
