import Mathlib.Tactic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Differentiation of interval integrals with moving limits

The moving-upper-limit theorem separates the parameter derivative on the fixed
interval at the base point from the fundamental-theorem contribution of the
moving endpoint. The remaining mixed correction is proved to be second order
using the same local derivative domination hypothesis. Two applications on a
common fixed window then prove the corresponding two-moving-boundary rule,
conditionally on explicit measurability, integrability, derivative-bound, and
boundary regularity hypotheses.
-/

namespace GeoLean.Continuum.MovingUpperLimit

open MeasureTheory Set Filter Metric Asymptotics
open scoped Topology Interval

/-- Differentiate `y ↦ ∫ z in depth..surface y, anomaly y z` at `x`.

All vertical regularity is required on one fixed window containing `depth`
and every nearby surface elevation. The horizontal derivative is locally
bounded by a constant on that window. The boundary profile is continuous and
satisfies the local measurability premise needed by FTC-1. -/
theorem hasDerivAt_integral_moving_upper_of_dominated_loc_of_deriv_le
    (lower upper depth x radius bound surfaceRate : ℝ)
    (surface : ℝ → ℝ) (anomaly anomalyX : ℝ → ℝ → ℝ)
    (radiusPositive : 0 < radius)
    (depthMem : depth ∈ Icc lower upper)
    (surfaceMem : ∀ y ∈ Metric.ball x radius, surface y ∈ Icc lower upper)
    (anomalyMeasurable : ∀ y ∈ Metric.ball x radius,
      AEStronglyMeasurable (anomaly y) (volume.restrict (Icc lower upper)))
    (anomalyIntegrable : ∀ y ∈ Metric.ball x radius,
      Integrable (anomaly y) (volume.restrict (Icc lower upper)))
    (anomalyXMeasurable : AEStronglyMeasurable (anomalyX x)
      (volume.restrict (Icc lower upper)))
    (rateBound : ∀ z ∈ Icc lower upper, ∀ y ∈ Metric.ball x radius,
      ‖anomalyX y z‖ ≤ bound)
    (pointwiseDerivative : ∀ z ∈ Icc lower upper,
      ∀ y ∈ Metric.ball x radius,
        HasDerivAt (fun w => anomaly w z) (anomalyX y z) y)
    (surfaceDerivative : HasDerivAt surface surfaceRate x)
    (boundaryMeasurable :
      StronglyMeasurableAtFilter (anomaly x) (𝓝 (surface x)))
    (boundaryContinuous : ContinuousAt (anomaly x) (surface x)) :
    HasDerivAt (fun y => ∫ z in depth..surface y, anomaly y z)
      ((∫ z in depth..surface x, anomalyX x z) +
        anomaly x (surface x) * surfaceRate) x := by
  have xMem : x ∈ Metric.ball x radius := Metric.mem_ball_self radiusPositive
  have window_uIoc {a b : ℝ} (ha : a ∈ Icc lower upper)
      (hb : b ∈ Icc lower upper) : Ι a b ⊆ Icc lower upper :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  have intervalIntegrable_anomaly (y : ℝ) (hy : y ∈ Metric.ball x radius)
      {a b : ℝ} (ha : a ∈ Icc lower upper) (hb : b ∈ Icc lower upper) :
      IntervalIntegrable (anomaly y) volume a b :=
    intervalIntegrable_iff.mpr
      (IntegrableOn.mono_set (anomalyIntegrable y hy) (window_uIoc ha hb))
  have fixedPart : HasDerivAt
      (fun y => ∫ z in depth..surface x, anomaly y z)
      (∫ z in depth..surface x, anomalyX x z) x := by
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := anomaly) (F' := anomalyX) (x₀ := x) (a := depth)
      (b := surface x) (μ := volume) (bound := fun _ => bound)
      radiusPositive
      (by
        filter_upwards [Metric.ball_mem_nhds x radiusPositive] with y hy
        exact (anomalyMeasurable y hy).mono_set
          (window_uIoc depthMem (surfaceMem x xMem)))
      (intervalIntegrable_anomaly x xMem depthMem (surfaceMem x xMem))
      ((anomalyXMeasurable).mono_set
        (window_uIoc depthMem (surfaceMem x xMem)))
      (by
        filter_upwards [] with z
        intro hz y hy
        exact rateBound z (window_uIoc depthMem (surfaceMem x xMem) hz) y hy)
      (continuous_const.intervalIntegrable depth (surface x))
      (by
        filter_upwards [] with z
        intro hz y hy
        exact pointwiseDerivative z
          (window_uIoc depthMem (surfaceMem x xMem) hz) y hy)).2
  have primitive : HasDerivAt
      (fun s => ∫ z in surface x..s, anomaly x z)
      (anomaly x (surface x)) (surface x) := by
    exact intervalIntegral.integral_hasDerivAt_right
      (intervalIntegrable_anomaly x xMem (surfaceMem x xMem) (surfaceMem x xMem))
      boundaryMeasurable boundaryContinuous
  have boundaryPart : HasDerivAt
      (fun y => ∫ z in surface x..surface y, anomaly x z)
      (anomaly x (surface x) * surfaceRate) x := by
    simpa only [Function.comp_def] using primitive.comp x surfaceDerivative
  let correction : ℝ → ℝ := fun y =>
    ∫ z in surface x..surface y, anomaly y z - anomaly x z
  have correctionBigO : correction =O[𝓝 x]
      fun y => (y - x) * (surface y - surface x) := by
    refine IsBigO.of_bound |bound| ?_
    filter_upwards [Metric.ball_mem_nhds x radiusPositive] with y hy
    calc
      ‖correction y‖ ≤ (|bound| * ‖y - x‖) * |surface y - surface x| := by
        simp only [correction]
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro z hz
        have hzWindow : z ∈ Icc lower upper :=
          window_uIoc (surfaceMem x xMem) (surfaceMem y hy) hz
        exact (convex_ball x radius).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw => (pointwiseDerivative z hzWindow w hw).hasDerivWithinAt)
          (fun w hw => (rateBound z hzWindow w hw).trans (le_abs_self bound))
          (Metric.mem_ball_self radiusPositive) hy
      _ = |bound| * ‖(y - x) * (surface y - surface x)‖ := by
        simp only [norm_mul, Real.norm_eq_abs]
        ring
  have productBigO : (fun y => (y - x) * (surface y - surface x)) =O[𝓝 x]
      fun y => (y - x) * (y - x) :=
    (isBigO_refl (fun y : ℝ => y - x) (𝓝 x)).mul surfaceDerivative.isBigO_sub
  have squareLittleO : (fun y : ℝ => (y - x) * (y - x)) =o[𝓝 x]
      fun y => y - x := by
    rw [← isLittleO_norm_left]
    simpa only [norm_mul, pow_two] using
      (isLittleO_pow_sub_sub x (show 1 < 2 by norm_num))
  have correctionLittleO : correction =o[𝓝 x] fun y => y - x :=
    (correctionBigO.trans productBigO).trans_isLittleO squareLittleO
  have correctionPart : HasDerivAt correction 0 x := by
    rw [hasDerivAt_iff_isLittleO]
    simpa only [correction, intervalIntegral.integral_same, sub_self, zero_sub,
      neg_zero, smul_zero, sub_zero] using correctionLittleO
  have decomposition : (fun y => ∫ z in depth..surface y, anomaly y z) =ᶠ[𝓝 x]
      (fun y => (∫ z in depth..surface x, anomaly y z) +
        (∫ z in surface x..surface y, anomaly x z) + correction y) := by
    filter_upwards [Metric.ball_mem_nhds x radiusPositive] with y hy
    have hyMove : IntervalIntegrable (anomaly y) volume (surface x) (surface y) :=
      intervalIntegrable_anomaly y hy (surfaceMem x xMem) (surfaceMem y hy)
    have hxMove : IntervalIntegrable (anomaly x) volume (surface x) (surface y) :=
      intervalIntegrable_anomaly x xMem (surfaceMem x xMem) (surfaceMem y hy)
    have hyFixed : IntervalIntegrable (anomaly y) volume depth (surface x) :=
      intervalIntegrable_anomaly y hy depthMem (surfaceMem x xMem)
    have movingSplit : (∫ z in surface x..surface y, anomaly y z) =
        (∫ z in surface x..surface y, anomaly x z) + correction y := by
      simp only [correction, intervalIntegral.integral_sub hyMove hxMove]
      ring
    calc
      (∫ z in depth..surface y, anomaly y z) =
          (∫ z in depth..surface x, anomaly y z) +
            ∫ z in surface x..surface y, anomaly y z :=
        (intervalIntegral.integral_add_adjacent_intervals hyFixed hyMove).symm
      _ = _ := by rw [movingSplit, add_assoc]
  simpa only [add_zero] using
    ((fixedPart.add boundaryPart).add correctionPart).congr_of_eventuallyEq decomposition

/-- Differentiate `y ↦ ∫ z in bed y..surface y, anomaly y z` at `x`.

Both moving boundaries are handled by two applications of the moving-upper-
limit theorem. All vertical regularity is required on one fixed window
containing both nearby boundary elevations. The horizontal derivative is
locally bounded by a constant on that window, and both boundary profiles
satisfy the local measurability and continuity premises needed by FTC-1. -/
theorem hasDerivAt_integral_moving_bounds_of_dominated_loc_of_deriv_le
    (lower upper x radius bound bedRate surfaceRate : ℝ)
    (bed surface : ℝ → ℝ) (anomaly anomalyX : ℝ → ℝ → ℝ)
    (radiusPositive : 0 < radius)
    (bedMem : ∀ y ∈ Metric.ball x radius, bed y ∈ Icc lower upper)
    (surfaceMem : ∀ y ∈ Metric.ball x radius, surface y ∈ Icc lower upper)
    (anomalyMeasurable : ∀ y ∈ Metric.ball x radius,
      AEStronglyMeasurable (anomaly y) (volume.restrict (Icc lower upper)))
    (anomalyIntegrable : ∀ y ∈ Metric.ball x radius,
      Integrable (anomaly y) (volume.restrict (Icc lower upper)))
    (anomalyXMeasurable : AEStronglyMeasurable (anomalyX x)
      (volume.restrict (Icc lower upper)))
    (rateBound : ∀ z ∈ Icc lower upper, ∀ y ∈ Metric.ball x radius,
      ‖anomalyX y z‖ ≤ bound)
    (pointwiseDerivative : ∀ z ∈ Icc lower upper,
      ∀ y ∈ Metric.ball x radius,
        HasDerivAt (fun w => anomaly w z) (anomalyX y z) y)
    (bedDerivative : HasDerivAt bed bedRate x)
    (surfaceDerivative : HasDerivAt surface surfaceRate x)
    (upperBoundaryMeasurable :
      StronglyMeasurableAtFilter (anomaly x) (𝓝 (surface x)))
    (upperBoundaryContinuous : ContinuousAt (anomaly x) (surface x))
    (lowerBoundaryMeasurable :
      StronglyMeasurableAtFilter (anomaly x) (𝓝 (bed x)))
    (lowerBoundaryContinuous : ContinuousAt (anomaly x) (bed x)) :
    HasDerivAt (fun y => ∫ z in bed y..surface y, anomaly y z)
      ((∫ z in bed x..surface x, anomalyX x z) +
        anomaly x (surface x) * surfaceRate -
        anomaly x (bed x) * bedRate) x := by
  have xMem : x ∈ Metric.ball x radius := Metric.mem_ball_self radiusPositive
  have window_uIoc {a b : ℝ} (ha : a ∈ Icc lower upper)
      (hb : b ∈ Icc lower upper) : Ι a b ⊆ Icc lower upper :=
    uIoc_subset_uIcc.trans (uIcc_subset_Icc ha hb)
  have intervalIntegrable_anomaly (y : ℝ) (hy : y ∈ Metric.ball x radius)
      {a b : ℝ} (ha : a ∈ Icc lower upper) (hb : b ∈ Icc lower upper) :
      IntervalIntegrable (anomaly y) volume a b :=
    intervalIntegrable_iff.mpr
      (IntegrableOn.mono_set (anomalyIntegrable y hy) (window_uIoc ha hb))
  have upperPart : HasDerivAt
      (fun y => ∫ z in bed x..surface y, anomaly y z)
      ((∫ z in bed x..surface x, anomalyX x z) +
        anomaly x (surface x) * surfaceRate) x :=
    hasDerivAt_integral_moving_upper_of_dominated_loc_of_deriv_le
      lower upper (bed x) x radius bound surfaceRate surface anomaly anomalyX
      radiusPositive (bedMem x xMem) surfaceMem anomalyMeasurable
      anomalyIntegrable anomalyXMeasurable rateBound pointwiseDerivative
      surfaceDerivative upperBoundaryMeasurable upperBoundaryContinuous
  have lowerPart : HasDerivAt
      (fun y => ∫ z in bed x..bed y, anomaly y z)
      ((∫ z in bed x..bed x, anomalyX x z) +
        anomaly x (bed x) * bedRate) x :=
    hasDerivAt_integral_moving_upper_of_dominated_loc_of_deriv_le
      lower upper (bed x) x radius bound bedRate bed anomaly anomalyX
      radiusPositive (bedMem x xMem) bedMem anomalyMeasurable
      anomalyIntegrable anomalyXMeasurable rateBound pointwiseDerivative
      bedDerivative lowerBoundaryMeasurable lowerBoundaryContinuous
  have decomposition : (fun y => ∫ z in bed y..surface y, anomaly y z) =ᶠ[𝓝 x]
      (fun y => (∫ z in bed x..surface y, anomaly y z) -
        ∫ z in bed x..bed y, anomaly y z) := by
    filter_upwards [Metric.ball_mem_nhds x radiusPositive] with y hy
    have hBed : IntervalIntegrable (anomaly y) volume (bed x) (bed y) :=
      intervalIntegrable_anomaly y hy (bedMem x xMem) (bedMem y hy)
    have hSurface : IntervalIntegrable (anomaly y) volume (bed y) (surface y) :=
      intervalIntegrable_anomaly y hy (bedMem y hy) (surfaceMem y hy)
    linarith [intervalIntegral.integral_add_adjacent_intervals hBed hSurface]
  simpa only [intervalIntegral.integral_same, zero_add, add_sub_assoc] using
    (upperPart.sub lowerPart).congr_of_eventuallyEq decomposition

#print axioms hasDerivAt_integral_moving_upper_of_dominated_loc_of_deriv_le
#print axioms hasDerivAt_integral_moving_bounds_of_dominated_loc_of_deriv_le

end GeoLean.Continuum.MovingUpperLimit
