import Mathlib.Data.Matrix.Mul
import GeoLean.Statistics.QuantileDeltaMapping
import GeoLean.Statistics.EmpiricalRankReordering
import GeoLean.Statistics.StrictEnergyScore

/-!
# Cannon (2018), multivariate quantile mapping

The single-step equations use rotation, absolute quantile delta
mapping in the rotated coordinates, and back-rotation. The empirical
rank interpolation used by the caller supplies ranks in [0,1].
The final ordinal reorder restores the QDM marginal samples.
-/

namespace GeoLean.Statistics.Cannon2018MBCn

open MeasureTheory Set
open QuantileDeltaMapping (absolute absolute_change relative relative_change typeSeven)
open EmpiricalRankReordering (reorder empiricalLaw ordinalRank)
open RealLawQuantile (quantile)

variable {d historical projected observed : ℕ}

noncomputable section

def rotate {rows : ℕ} (X : Matrix (Fin rows) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :=
  X * R

def rotateBack {rows : ℕ} (X : Matrix (Fin rows) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ) :=
  X * R.transpose

theorem rotateBack_rotate {rows : ℕ} (X : Matrix (Fin rows) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (h : R * R.transpose = 1) : rotateBack (rotate X R) R = X := by
  simp [rotateBack, rotate, Matrix.mul_assoc, h]

theorem rotate_rotateBack {rows : ℕ} (X : Matrix (Fin rows) (Fin d) ℝ) (R : Matrix (Fin d) (Fin d) ℝ)
    (h : R.transpose * R = 1) : rotate (rotateBack X R) R = X := by
  simp [rotateBack, rotate, Matrix.mul_assoc, h]

abbrev Level := Icc (0 : ℝ) 1

def correctedHistorical [NeZero observed] (T : Matrix (Fin observed) (Fin d) ℝ)
    (ranks : Fin historical → Fin d → Level) : Matrix (Fin historical) (Fin d) ℝ :=
  fun i col => typeSeven (fun j => T j col) (ranks i col)

def correctedProjection [NeZero historical] [NeZero observed] (S : Matrix (Fin historical) (Fin d) ℝ)
    (P : Matrix (Fin projected) (Fin d) ℝ) (T : Matrix (Fin observed) (Fin d) ℝ)
    (ranks : Fin projected → Fin d → Level) : Matrix (Fin projected) (Fin d) ℝ :=
  fun i col => absolute (P i col) (typeSeven (fun j => S j col) (ranks i col))
    (typeSeven (fun j => T j col) (ranks i col))

/-- One application of Eqs. (5)–(7), using ranks estimated in the rotated coordinates. -/
def iteration [NeZero historical] [NeZero observed] (R : Matrix (Fin d) (Fin d) ℝ)
    (S : Matrix (Fin historical) (Fin d) ℝ) (P : Matrix (Fin projected) (Fin d) ℝ)
    (T : Matrix (Fin observed) (Fin d) ℝ)
    (sourceRanks : Fin historical → Fin d → Level) (projectedRanks : Fin projected → Fin d → Level) :
    Matrix (Fin historical) (Fin d) ℝ × Matrix (Fin projected) (Fin d) ℝ :=
  (rotateBack (correctedHistorical (rotate T R) sourceRanks) R,
   rotateBack (correctedProjection (rotate S R) (rotate P R) (rotate T R) projectedRanks) R)

theorem rotated_projection_change [NeZero historical] [NeZero observed] (R : Matrix (Fin d) (Fin d) ℝ)
    (hR : R.transpose * R = 1)
    (S : Matrix (Fin historical) (Fin d) ℝ) (P : Matrix (Fin projected) (Fin d) ℝ)
    (T : Matrix (Fin observed) (Fin d) ℝ)
    (sourceRanks : Fin historical → Fin d → Level) (projectedRanks : Fin projected → Fin d → Level)
    (i : Fin projected) (col : Fin d) :
    let p := projectedRanks i col
    (rotate (iteration R S P T sourceRanks projectedRanks).2 R) i col -
      typeSeven (fun j => rotate T R j col) p =
      rotate P R i col - typeSeven (fun j => rotate S R j col) p := by
  dsimp [iteration]
  rw [rotate_rotateBack _ _ hR]
  exact absolute_change _ _ _

/-- Eq. (4), at the Euclidean exponent printed in the paper. -/
theorem energy_distance_eq_zero (F G : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable (fun x => ‖x‖) F) (hG : Integrable (fun x => ‖x‖) G) :
    0 ≤ StrictEnergyScore.distance 1 F G ∧ (StrictEnergyScore.distance 1 F G = 0 ↔ F = G) := by
  have hd (L : Measure (EuclideanSpace ℝ (Fin d))) : StrictEnergyScore.distance 1 L L = 0 := by
    unfold StrictEnergyScore.distance
    ring
  by_cases he : F = G
  · subst G
    simp [hd]
  · have h := StrictEnergyScore.distance_positive 1 (by norm_num : (1 : ℝ) ∈ Ioo 0 2)
        (by simpa using hF) (by simpa using hG) he
    exact ⟨h.le, ⟨fun hzero => False.elim (h.ne' hzero), fun heq => False.elim (he heq)⟩⟩

theorem matching_target_has_strictly_smaller_distance (F G : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (hF : Integrable (fun x => ‖x‖) F) (hG : Integrable (fun x => ‖x‖) G) (hne : G ≠ F) :
    StrictEnergyScore.distance 1 F F < StrictEnergyScore.distance 1 G F := by
  rw [(energy_distance_eq_zero F F hF hF).2.mpr rfl]
  have h := energy_distance_eq_zero G F hG hF
  exact lt_of_le_of_ne h.1 (ne_comm.mp (hne ∘ h.2.mp))

def restore {rows : ℕ} (donor template : Matrix (Fin rows) (Fin d) ℝ) :
    Matrix (Fin rows) (Fin d) ℝ :=
  fun i col => reorder (fun j => donor j col) (fun j => template j col) i

theorem restoration_preserves_marginal {rows : ℕ} (donor template : Matrix (Fin rows) (Fin d) ℝ)
    (col : Fin d) : empiricalLaw (fun i => restore donor template i col) = empiricalLaw (fun i => donor i col) :=
  EmpiricalRankReordering.empiricalLaw_reorder _ _

theorem restoration_preserves_ordinal_ranks {rows : ℕ} (donor template : Matrix (Fin rows) (Fin d) ℝ)
    (col : Fin d) (hd : Function.Injective (fun i => donor i col)) :
    ordinalRank (fun i => restore donor template i col) = ordinalRank (fun i => template i col) :=
  EmpiricalRankReordering.ordinalRank_reorder_of_injective _ _ hd

theorem restoration_preserves_absolute_change {rows : ℕ} (donor template : Matrix (Fin rows) (Fin d) ℝ)
    (col : Fin d) (p projectedValue history baseline : ℝ)
    (h : quantile (empiricalLaw (fun i => donor i col)) p = absolute projectedValue history baseline) :
    quantile (empiricalLaw (fun i => restore donor template i col)) p - baseline =
      projectedValue - history := by
  rw [restoration_preserves_marginal, h, absolute_change]

theorem restoration_preserves_relative_change {rows : ℕ} (donor template : Matrix (Fin rows) (Fin d) ℝ)
    (col : Fin d) (p projectedValue history baseline : ℝ)
    (h : quantile (empiricalLaw (fun i => donor i col)) p = relative projectedValue history baseline)
    (hbaseline : 0 < baseline) :
    quantile (empiricalLaw (fun i => restore donor template i col)) p / baseline =
      projectedValue / history := by
  rw [restoration_preserves_marginal, h, relative_change _ _ _ hbaseline.ne']

end

end GeoLean.Statistics.Cannon2018MBCn
