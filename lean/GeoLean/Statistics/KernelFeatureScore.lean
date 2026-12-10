import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Kernel scores represented by Hilbert space features

For an integrable feature map the squared distance between its forecast mean
and observed value gives the population kernel score. Its coordinate series
is indexed by a Hilbert basis. A sequential series additionally requires a
countable basis for the relevant feature space.
-/

namespace GeoLean.Statistics.KernelFeatureScore

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

def featureKernel (feature : X → H) (x y : X) : ℝ := ⟪feature x, feature y⟫_ℝ

def meanScore (feature : X → H) (P : Measure X) (y : X) : ℝ :=
  (1 / 2) * ‖(∫ x, feature x ∂P) - feature y‖ ^ 2

theorem kernel_expectations (feature : X → H) (P : Measure X) (y : X)
    (hP : Integrable feature P) :
    meanScore feature P y =
      (1 / 2) * (∫ x, ∫ z, featureKernel feature x z ∂P ∂P) +
        (1 / 2) * featureKernel feature y y - ∫ x, featureKernel feature x y ∂P := by
  let m := ∫ x, feature x ∂P
  have cross : (∫ x, featureKernel feature x y ∂P) = ⟪m, feature y⟫_ℝ := by
    simp only [featureKernel, real_inner_comm (feature y)]
    exact (innerSL ℝ (feature y)).integral_comp_comm hP
  have joint : (∫ x, ∫ z, featureKernel feature x z ∂P ∂P) = ⟪m, m⟫_ℝ := by
    have inner_integral (x : X) : (∫ z, featureKernel feature x z ∂P) = ⟪feature x, m⟫_ℝ :=
      (innerSL ℝ (feature x)).integral_comp_comm hP
    simp_rw [inner_integral, real_inner_comm m]
    exact (innerSL ℝ m).integral_comp_comm hP
  rw [joint, cross, meanScore, featureKernel]
  change (1 / 2 : ℝ) * ‖m - feature y‖ ^ 2 = _
  rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

theorem coordinate_series {I : Type*} (basis : HilbertBasis I ℝ H)
    (feature : X → H) (P : Measure X) (y : X) (hP : Integrable feature P) :
    HasSum (fun i => ((∫ x, ⟪basis i, feature x⟫_ℝ ∂P) - ⟪basis i, feature y⟫_ℝ) ^ 2)
      (2 * meanScore feature P y) := by
  let d := (∫ x, feature x ∂P) - feature y
  have coords (i : I) :
      (∫ x, ⟪basis i, feature x⟫_ℝ ∂P) - ⟪basis i, feature y⟫_ℝ = ⟪basis i, d⟫_ℝ := by
    rw [show (∫ x, ⟪basis i, feature x⟫_ℝ ∂P) =
        ⟪basis i, (∫ x, feature x ∂P)⟫_ℝ from (innerSL ℝ (basis i)).integral_comp_comm hP]
    rw [show d = (∫ x, feature x ∂P) - feature y from rfl, inner_sub_right]
  simp_rw [coords, pow_two]
  have h := basis.hasSum_inner_mul_inner d d
  simp_rw [real_inner_comm _ d] at h
  rw [real_inner_self_eq_norm_sq] at h
  have scale : 2 * meanScore feature P y = ‖d‖ ^ 2 := by unfold meanScore d; ring
  rwa [scale]

theorem coordinate_score {I : Type*} (basis : HilbertBasis I ℝ H)
    (feature : X → H) (P : Measure X) (y : X) (hP : Integrable feature P) :
    meanScore feature P y =
      (1 / 2) * ∑' i, ((∫ x, ⟪basis i, feature x⟫_ℝ ∂P) - ⟪basis i, feature y⟫_ℝ) ^ 2 := by
  rw [(coordinate_series basis feature P y hP).tsum_eq]
  ring

end

end GeoLean.Statistics.KernelFeatureScore
