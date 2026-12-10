import Mathlib

/-!
# Clipped quadratic neighborhood weights

Inside the radius, the raw weight is one minus squared relative
distance. A populated interior is needed for normalization.
-/

namespace GeoLean.Statistics.NeighborhoodTaper

open Finset

variable {Cell : Type*} [Fintype Cell]

noncomputable section

def raw (radius distance : ℝ) : ℝ := max (1 - (distance / radius) ^ 2) 0

def weight (radius : ℝ) (distance : Cell → ℝ) (cell : Cell) : ℝ :=
  raw radius (distance cell) / ∑ x, raw radius (distance x)

theorem raw_nonneg (radius distance : ℝ) : 0 ≤ raw radius distance := le_max_right _ _

theorem raw_pos_iff (radius distance : ℝ) (hr : 0 < radius) (hd : 0 ≤ distance) :
    0 < raw radius distance ↔ distance < radius := by
  have hdiv : 0 ≤ distance / radius := div_nonneg hd hr.le
  have hs : (distance / radius) ^ 2 < (1 : ℝ) ^ 2 ↔ distance / radius < 1 :=
    sq_lt_sq₀ hdiv zero_le_one
  simp only [raw, lt_max_iff, lt_self_iff_false, or_false, sub_pos]
  simpa [div_lt_iff₀ hr] using hs

theorem weight_nonneg (radius : ℝ) (distance : Cell → ℝ) (cell : Cell) :
    0 ≤ weight radius distance cell :=
  div_nonneg (raw_nonneg _ _) (Finset.sum_nonneg (fun _ _ => raw_nonneg _ _))

theorem weight_eq_zero_of_radius_le (radius : ℝ) (distance : Cell → ℝ) (cell : Cell)
    (hr : 0 < radius) (hd : radius ≤ distance cell) : weight radius distance cell = 0 := by
  have h := (raw_pos_iff radius (distance cell) hr (hr.le.trans hd)).not.mpr hd.not_gt
  rw [weight, le_antisymm (le_of_not_gt h) (raw_nonneg _ _), zero_div]

theorem weight_sum (radius : ℝ) (distance : Cell → ℝ) (hr : 0 < radius)
    (hclose : ∃ x, 0 ≤ distance x ∧ distance x < radius) :
    ∑ x, weight radius distance x = 1 := by
  obtain ⟨x, hx₀, hx⟩ := hclose
  have hp := (raw_pos_iff radius (distance x) hr hx₀).mpr hx
  have hs : 0 < ∑ t, raw radius (distance t) :=
    hp.trans_le (Finset.single_le_sum (fun _ _ => raw_nonneg _ _) (mem_univ x))
  simp only [weight, ← Finset.sum_div, div_self hs.ne']

end

end GeoLean.Statistics.NeighborhoodTaper
