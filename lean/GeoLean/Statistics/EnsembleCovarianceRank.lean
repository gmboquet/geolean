import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Rank of a centered ensemble covariance

Centering by the ensemble mean gives a nontrivial null vector in member
space. Every scalar normalization of its Gram matrix has rank at most the
number of members minus one.
-/

namespace GeoLean.Statistics.EnsembleCovarianceRank

open Matrix
open scoped BigOperators

noncomputable section

variable {Site Member : Type*} [Fintype Site] [Fintype Member]

def centered (x : Member → Site → ℝ) : Matrix Site Member ℝ :=
  Matrix.of fun i j => x j i - (∑ k, x k i) / (Fintype.card Member : ℝ)

def sampleCovariance (scale : ℝ) (x : Member → Site → ℝ) : Matrix Site Site ℝ :=
  scale • (centered x * (centered x)ᵀ)

omit [Fintype Site] in
theorem centered_mulVec_one [Nonempty Member] (x : Member → Site → ℝ) :
    centered x *ᵥ (fun _ => 1) = 0 := by
  ext i
  simp only [mulVec, dotProduct, centered, Matrix.of_apply, mul_one, Pi.zero_apply,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp [Fintype.card_ne_zero]
  simp

theorem sample_covariance_rank [Nonempty Member] (scale : ℝ) (x : Member → Site → ℝ) :
    (sampleCovariance scale x).rank ≤ Fintype.card Member - 1 := by
  classical
  let A := centered x
  have h₀ : (fun _ : Member => (1 : ℝ)) ≠ 0 := by
    intro h
    have h' := congrFun h (Classical.choice (inferInstance : Nonempty Member))
    norm_num at h'
  have hker : 0 < Module.finrank ℝ (LinearMap.ker A.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨fun _ => 1, LinearMap.mem_ker.mpr (centered_mulVec_one x)⟩, ?_⟩
    exact fun h => h₀ (congrArg Subtype.val h)
  have hdim := A.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, Module.finrank_pi] at hdim
  have hr : A.rank ≤ Fintype.card Member - 1 := by omega
  unfold sampleCovariance
  rw [← Matrix.mul_smul]
  exact (Matrix.rank_mul_le_left _ _).trans hr

theorem singular_when_members_le_sites [Nonempty Member] [DecidableEq Site]
    (scale : ℝ) (x : Member → Site → ℝ) (h : Fintype.card Member ≤ Fintype.card Site) :
    (sampleCovariance scale x).det = 0 := by
  by_contra hdet
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hr := Matrix.rank_of_isUnit _ hunit
  have hb := sample_covariance_rank scale x
  have hp : 0 < Fintype.card Member := Fintype.card_pos
  omega

end

end GeoLean.Statistics.EnsembleCovarianceRank
