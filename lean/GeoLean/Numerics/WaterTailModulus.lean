import GeoLean.Numerics.ConservativeTailDifference
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.Sequences
import Mathlib.Tactic

/-!
# Space-time modulus for conserved suffix inventories

A downstream ramp approximates the sharp suffix from below. Its weak
balance pairs interior fluxes only with the spatial slope. Fluxes across
the outer footprint and signed source exchanges have separate absolute
budgets. The distinction remains necessary on a footprint with holes.

All conclusions are conditional on the stated integrated bounds. The compact
quantity below is a scalar water tail, not the full depth and momentum field.
-/

namespace GeoLean.Numerics.WaterTailModulus

open Filter Set
open scoped BigOperators BoundedContinuousFunction Interval Topology

/-- A ramp that begins at the cut and reaches one a radius downstream. -/
noncomputable def downstreamRamp (cut radius coordinate : ℝ) : ℝ :=
  min 1 (max ((coordinate - cut) / radius) 0)

theorem downstreamRamp_nonnegative (cut radius coordinate : ℝ) :
    0 ≤ downstreamRamp cut radius coordinate :=
  le_min zero_le_one (le_max_right _ _)

theorem downstreamRamp_le_one (cut radius coordinate : ℝ) :
    downstreamRamp cut radius coordinate ≤ 1 :=
  min_le_left _ _

theorem downstreamRamp_zero {cut radius coordinate : ℝ} (positive : 0 < radius)
    (upstream : coordinate ≤ cut) : downstreamRamp cut radius coordinate = 0 := by
  unfold downstreamRamp
  rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr upstream) positive.le),
    min_eq_right zero_le_one]

theorem downstreamRamp_one {cut radius coordinate : ℝ} (positive : 0 < radius)
    (downstream : cut + radius ≤ coordinate) : downstreamRamp cut radius coordinate = 1 := by
  have slope : 1 ≤ (coordinate - cut) / radius :=
    (le_div_iff₀ positive).2 (by linarith)
  unfold downstreamRamp
  exact min_eq_left (slope.trans (le_max_left _ _))

/-- The slope bound for the continuous ramp. The same bound applies to
translated cell averages, by integration of pointwise differences. -/
theorem downstreamRamp_displacement_le {cut radius x y : ℝ}
    (positive : 0 < radius) :
    |downstreamRamp cut radius x - downstreamRamp cut radius y| ≤ |x - y| / radius := by
  unfold downstreamRamp
  calc
    _ ≤ |max ((x - cut) / radius) 0 - max ((y - cut) / radius) 0| := by
      exact (abs_min_sub_min_le_max _ _ _ _).trans
        (max_le (by simp) (le_refl _))
    _ ≤ |(x - cut) / radius - (y - cut) / radius| := abs_max_sub_max_le_abs _ _ _
    _ = |x - y| / radius := by
      rw [← sub_div, abs_div, abs_of_pos positive]
      congr 2 <;> ring

/-- Square of strip inventory is bounded by strip area times the
depth-square inventory. Use the pieces of cells actually in the strip. -/
theorem weighted_strip_inventory_sq_le {Cell : Type*} (strip : Finset Cell)
    (area depth : Cell → ℝ) (areaNonnegative : ∀ c ∈ strip, 0 ≤ area c) :
    (∑ c ∈ strip, area c * depth c) ^ 2 ≤
      (∑ c ∈ strip, area c) * (∑ c ∈ strip, area c * depth c ^ 2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul strip areaNonnegative
  · intro c member
    exact mul_nonneg (areaNonnegative c member) (sq_nonneg _)
  · intro c _
    ring

/-- Give the Cauchy–Schwarz strip bound in terms of a transverse measure
cap and a depth-square cap, including dry strips of zero measure. -/
theorem weighted_strip_inventory_le {Cell : Type*} (strip : Finset Cell)
    (area depth : Cell → ℝ) {transverse radius squareCap : ℝ}
    (areaNonnegative : ∀ c ∈ strip, 0 ≤ area c)
    (transverseNonnegative : 0 ≤ transverse) (radiusNonnegative : 0 ≤ radius)
    (areaBound : ∑ c ∈ strip, area c ≤ transverse * radius)
    (squareBound : ∑ c ∈ strip, area c * depth c ^ 2 ≤ squareCap) :
    (∑ c ∈ strip, area c * depth c) ≤ Real.sqrt (transverse * radius * squareCap) := by
  have hprod := mul_le_mul areaBound squareBound
    (Finset.sum_nonneg (fun c member => mul_nonneg (areaNonnegative c member) (sq_nonneg _)))
    (mul_nonneg transverseNonnegative radiusNonnegative)
  have hsqrt := Real.sqrt_le_sqrt ((weighted_strip_inventory_sq_le strip area depth areaNonnegative).trans hprod)
  rw [Real.sqrt_sq_eq_abs] at hsqrt
  exact (le_abs_self _).trans hsqrt

/-- For a real ramp radius the squared complement on the downstream
strip integrates to exactly one third of the strip length. -/
theorem integral_downstream_taper_sq (cut : ℝ) {radius : ℝ} (positive : 0 < radius) :
    (∫ z in cut..cut + radius, (1 - (z - cut) / radius) ^ 2) = radius / 3 := by
  have integrand : (fun z : ℝ => (1 - (z - cut) / radius) ^ 2) =
      fun z => (cut + radius - z) ^ 2 / radius ^ 2 := by
    funext z
    field_simp [positive.ne'] <;> ring
  rw [integrand, intervalIntegral.integral_comp_sub_left (f := fun z : ℝ => z ^ 2 / radius ^ 2)]
  rw [sub_self, show cut + radius - cut = radius by ring, intervalIntegral.integral_div, integral_pow]
  norm_num <;> field_simp [positive.ne'] <;> ring

/-- Average a clipped affine taper into its whole cell. Outside the retained
segment the taper is zero. The squared mean multiplied by full length is
at most the exact integral of the squared taper on the retained segment. -/
theorem clipped_affine_taper_mean_sq_le {width length left right : ℝ}
    (widthPositive : 0 < width) (lengthNonnegative : 0 ≤ length) (contained : length ≤ width) :
    width * (length / width * ((left + right) / 2)) ^ 2 ≤
      length * ((left ^ 2 + left * right + right ^ 2) / 3) := by
  let mid := (left + right) / 2
  have hstep : width * (length / width * mid) ^ 2 = (length * mid) ^ 2 / width := by
    field_simp [widthPositive.ne'] <;> ring
  have extension : (length * mid) ^ 2 / width ≤ length * mid ^ 2 := by
    apply (div_le_iff₀ widthPositive).2
    have h := mul_nonneg (mul_nonneg lengthNonnegative (sq_nonneg mid)) (sub_nonneg.mpr contained)
    nlinarith only [h]
  have variance : mid ^ 2 ≤ (left ^ 2 + left * right + right ^ 2) / 3 := by
    dsimp only [mid]
    nlinarith only [sq_nonneg (left - right)]
  rw [show (left + right) / 2 = mid from rfl, hstep]
  exact extension.trans (mul_le_mul_of_nonneg_left variance lengthNonnegative)

/-- The tapered strip estimate keeps the actual taper square, instead
of replacing it by the full area of the strip. When the cell means come
from one affine ramp and the footprint has maximum transverse measure
`width`, the geometry can bound this taper moment by `width * radius / 3`. -/
theorem tapered_strip_inventory_le {Cell : Type*} (strip : Finset Cell)
    (area taper depth : Cell → ℝ) {taperCap squareCap : ℝ}
    (areaNonnegative : ∀ c ∈ strip, 0 ≤ area c) (taperCapNonnegative : 0 ≤ taperCap)
    (taperBound : ∑ c ∈ strip, area c * taper c ^ 2 ≤ taperCap)
    (depthBound : ∑ c ∈ strip, area c * depth c ^ 2 ≤ squareCap) :
    (∑ c ∈ strip, area c * taper c * depth c) ≤ Real.sqrt (taperCap * squareCap) := by
  have hsquared :
      (∑ c ∈ strip, area c * taper c * depth c) ^ 2 ≤
        (∑ c ∈ strip, area c * taper c ^ 2) * (∑ c ∈ strip, area c * depth c ^ 2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul strip
    · exact fun c member => mul_nonneg (areaNonnegative c member) (sq_nonneg _)
    · exact fun c member => mul_nonneg (areaNonnegative c member) (sq_nonneg _)
    · intro c _
      ring
  have hprod := mul_le_mul taperBound depthBound
    (Finset.sum_nonneg (fun c member => mul_nonneg (areaNonnegative c member) (sq_nonneg _)))
    taperCapNonnegative
  have bound := Real.sqrt_le_sqrt (hsquared.trans hprod)
  rw [Real.sqrt_sq_eq_abs] at bound
  exact (le_abs_self _).trans bound

/-- The depth-square inventory of an affine temporal reconstruction is
bounded by the same affine combination of its endpoint inventories. -/
theorem weighted_interpolated_depth_sq_le {Cell : Type*} (cells : Finset Cell)
    (area before after : Cell → ℝ) {fraction : ℝ}
    (weight : ∀ c ∈ cells, 0 ≤ area c) (lower : 0 ≤ fraction) (upper : fraction ≤ 1) :
    (∑ c ∈ cells, area c * ((1 - fraction) * before c + fraction * after c) ^ 2) ≤
      (1 - fraction) * (∑ c ∈ cells, area c * before c ^ 2) +
        fraction * (∑ c ∈ cells, area c * after c ^ 2) := by
  calc
    _ ≤ ∑ c ∈ cells, area c * ((1 - fraction) * before c ^ 2 + fraction * after c ^ 2) := by
      refine Finset.sum_le_sum (fun c member => mul_le_mul_of_nonneg_left ?_ (weight c member))
      have variance := mul_nonneg (mul_nonneg lower (sub_nonneg.mpr upper))
        (sq_nonneg (before c - after c))
      nlinarith only [variance]
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> apply Finset.sum_congr rfl <;> intros <;> ring

/-- An affine time interpolation scales an exact weak balance by the
elapsed fraction of the support. Flux and source use the same fraction. -/
theorem affine_weak_balance_fraction {before after flux source a b : ℝ}
    (fullBalance : after - before = flux + source) :
    ((1 - b) * before + b * after) - ((1 - a) * before + a * after) =
      (b - a) * flux + (b - a) * source := by
  calc
    _ = (b - a) * (after - before) := by ring
    _ = _ := by rw [fullBalance, mul_add]

/-- Sum oriented interior face work with the ramp weight difference. For
uniform cells, `distance` is just the distance between adjacent centres. -/
theorem ramp_face_work_le {Face : Type*} (faces : Finset Face)
    (jump distance flux : Face → ℝ) {radius : ℝ}
    (slope : ∀ f ∈ faces, |jump f| ≤ distance f / radius) :
    |∑ f ∈ faces, jump f * flux f| ≤ (∑ f ∈ faces, distance f * |flux f|) / radius := by
  calc
    _ ≤ ∑ f ∈ faces, |jump f * flux f| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ f ∈ faces, (distance f * |flux f|) / radius := by
      refine Finset.sum_le_sum (fun f member => ?_)
      rw [abs_mul]
      calc
        _ ≤ (distance f / radius) * |flux f| :=
          mul_le_mul_of_nonneg_right (slope f member) (abs_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_div]

/-- Unit-bounded ramp weights leave at most the gross absolute exchange
work through the selected footprint boundary and its source terms. -/
theorem ramp_exchange_work_le {Term : Type*} (terms : Finset Term)
    (weight exchange : Term → ℝ) (bound : ∀ i ∈ terms, |weight i| ≤ 1) :
    |∑ i ∈ terms, weight i * exchange i| ≤ ∑ i ∈ terms, |exchange i| := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i member => ?_))
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (bound i member) (abs_nonneg (exchange i))

/-- The two horizontal Rusanov donor parts of a cell share its
opening velocity, so the signed velocity terms cancel in the common
speed cap. A missing face can be assigned zero reconstructed depth and
the common speed cap. Positive face-length and step factors can then be
applied to the resulting donor bound. -/
theorem rusanov_horizontal_donor_sum_le
    {depth eastDepth westDepth velocity eastSpeed westSpeed speedCap : ℝ}
    (depthNonnegative : 0 ≤ depth)
    (eastDepthBound : eastDepth ≤ depth) (westDepthBound : westDepth ≤ depth)
    (eastAdmitsVelocity : |velocity| ≤ eastSpeed) (westAdmitsVelocity : |velocity| ≤ westSpeed)
    (eastCap : eastSpeed ≤ speedCap) (westCap : westSpeed ≤ speedCap) :
    eastDepth * (eastSpeed + velocity) / 2 + westDepth * (westSpeed - velocity) / 2 ≤
      speedCap * depth := by
  have eastDirection : 0 ≤ eastSpeed + velocity := by
    linarith only [(neg_le_abs velocity).trans eastAdmitsVelocity]
  have westDirection : 0 ≤ westSpeed - velocity := by
    linarith only [(le_abs_self velocity).trans westAdmitsVelocity]
  have east := mul_le_mul_of_nonneg_right eastDepthBound eastDirection
  have west := mul_le_mul_of_nonneg_right westDepthBound westDirection
  have total := mul_le_mul_of_nonneg_left (add_le_add eastCap westCap) depthNonnegative
  nlinarith only [east, west, total]

/-- A below-indicator ramp makes the opening taper enter only the lower
tail-change bound and the closing taper only the upper bound. Gross boundary
and source additions and withdrawals can consequently be bounded separately. -/
theorem signed_tail_difference_le_ramp
    {first last rampFirst rampLast flux exchange beforeError afterError fluxError added removed : ℝ}
    (opening : 0 ≤ first - rampFirst ∧ first - rampFirst ≤ beforeError)
    (closing : 0 ≤ last - rampLast ∧ last - rampLast ≤ afterError)
    (weakBalance : rampLast - rampFirst = flux + exchange)
    (fluxBound : |flux| ≤ fluxError) (exchangeBound : -removed ≤ exchange ∧ exchange ≤ added) :
    -(fluxError + removed + beforeError) ≤ last - first ∧
      last - first ≤ fluxError + added + afterError := by
  obtain ⟨fluxLower, fluxUpper⟩ := abs_le.mp fluxBound
  constructor
  · linarith only [opening.2, closing.1, weakBalance, fluxLower, exchangeBound.1]
  · linarith only [opening.1, closing.2, weakBalance, fluxUpper, exchangeBound.2]

/-- The two sharp-minus-ramp defects both lie in the same positive
interval. Their difference therefore costs only one strip bound.
`exchange` includes the boundary of the footprint as well as sources. -/
theorem abs_tail_difference_le_ramp
    {first last rampFirst rampLast flux exchange stripBound fluxWork exchangeWork radius : ℝ}
    (firstDefect : 0 ≤ first - rampFirst ∧ first - rampFirst ≤ stripBound)
    (lastDefect : 0 ≤ last - rampLast ∧ last - rampLast ≤ stripBound)
    (weakBalance : rampLast - rampFirst = flux + exchange)
    (fluxBound : |flux| ≤ fluxWork / radius)
    (exchangeBound : |exchange| ≤ exchangeWork) :
    |last - first| ≤ stripBound + fluxWork / radius + exchangeWork := by
  have hstrip : |(last - rampLast) - (first - rampFirst)| ≤ stripBound :=
    abs_le.mpr ⟨by linarith only [lastDefect.1, firstDefect.2],
      by linarith only [lastDefect.2, firstDefect.1]⟩
  calc
    |last - first| = |((last - rampLast) - (first - rampFirst)) + (rampLast - rampFirst)| := by
      congr 1 <;> ring
    _ ≤ |(last - rampLast) - (first - rampFirst)| + |rampLast - rampFirst| := abs_add_le _ _
    _ ≤ _ := by
      have hrest : |rampLast - rampFirst| ≤ fluxWork / radius + exchangeWork := by
        rw [weakBalance]
        exact (abs_add_le _ _).trans (add_le_add fluxBound exchangeBound)
      linarith only [hstrip, hrest]

/-- Substitute the strip bound derived from a common depth-square and
cross-sectional measure cap. The estimate is uniform over cut positions
when those caps are common to the whole registered footprint. -/
theorem abs_tail_difference_le_l2_ramp
    {first last rampFirst rampLast flux exchange stripSquare fluxWork exchangeWork radius : ℝ}
    (firstDefect : 0 ≤ first - rampFirst ∧ first - rampFirst ≤ Real.sqrt (stripSquare * radius))
    (lastDefect : 0 ≤ last - rampLast ∧ last - rampLast ≤ Real.sqrt (stripSquare * radius))
    (weakBalance : rampLast - rampFirst = flux + exchange)
    (fluxBound : |flux| ≤ fluxWork / radius)
    (exchangeBound : |exchange| ≤ exchangeWork) :
    |last - first| ≤ Real.sqrt (stripSquare * radius) + fluxWork / radius + exchangeWork :=
  abs_tail_difference_le_ramp firstDefect lastDefect weakBalance fluxBound exchangeBound

/-- Arbitrary positive normalization of length allows the choice
`radius = lengthScale * duration^(2/3)`. If the work budgets have bounded
rates, the result is of order `duration^(1/3)` plus the direct exchange. -/
theorem time_modulus_of_all_ramp_bounds
    {first last stripSquare fluxRate exchangeRate duration lengthScale : ℝ}
    (durationPositive : 0 < duration) (lengthPositive : 0 < lengthScale)
    (stripNonnegative : 0 ≤ stripSquare)
    (rampEstimate : ∀ radius > 0,
      |last - first| ≤ Real.sqrt (stripSquare * radius) + fluxRate * duration / radius +
        exchangeRate * duration) :
    |last - first| ≤ (Real.sqrt (stripSquare * lengthScale) + fluxRate / lengthScale) *
        duration ^ (1 / 3 : ℝ) + exchangeRate * duration := by
  let root : ℝ := duration ^ (1 / 3 : ℝ)
  have rootPositive : 0 < root := Real.rpow_pos_of_pos durationPositive _
  have cube : root ^ 3 = duration := by
    dsimp only [root]
    rw [← Real.rpow_mul_natCast durationPositive.le (1 / 3 : ℝ) 3]
    norm_num
  have radiusPositive : 0 < lengthScale * root ^ 2 := mul_pos lengthPositive (pow_pos rootPositive _)
  have hsqrt : Real.sqrt (stripSquare * (lengthScale * root ^ 2)) =
      Real.sqrt (stripSquare * lengthScale) * root := by
    rw [← mul_assoc, Real.sqrt_mul (mul_nonneg stripNonnegative lengthPositive.le),
      Real.sqrt_sq rootPositive.le]
  have hflux : fluxRate * duration / (lengthScale * root ^ 2) = fluxRate / lengthScale * root := by
    apply (div_eq_iff radiusPositive.ne').2
    rw [← cube]
    field_simp [lengthPositive.ne'] <;> ring
  calc
    _ ≤ Real.sqrt (stripSquare * (lengthScale * root ^ 2)) +
          fluxRate * duration / (lengthScale * root ^ 2) + exchangeRate * duration :=
      rampEstimate _ radiusPositive
    _ = _ := by rw [hsqrt, hflux]; change _ = (_ + _) * root + _; ring

/-- Separate spatial strip and temporal ramp estimates combine by the
triangle inequality between two space-time evaluations. -/
theorem joint_tail_modulus (tail : ℝ → ℝ → ℝ)
    (spatialModulus temporalModulus : ℝ → ℝ)
    (spaceBound : ∀ x y t, |tail x t - tail y t| ≤ spatialModulus |x - y|)
    (timeBound : ∀ x t s, |tail x t - tail x s| ≤ temporalModulus |t - s|)
    (x y t s : ℝ) :
    |tail x t - tail y s| ≤ spatialModulus |x - y| + temporalModulus |t - s| := by
  calc
    _ = |(tail x t - tail y t) + (tail y t - tail y s)| := by congr 1 <;> ring
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add (spaceBound x y t) (timeBound y t s))

/-- A common metric modulus for a half-power spatial estimate,
a cube-root temporal estimate, and a linear exchange estimate. On a
Cartesian product equipped with the maximum metric, each coordinate
distance is bounded by the joint distance. -/
noncomputable def powerModulus (spatial temporal exchange distance : ℝ) : ℝ :=
  spatial * Real.sqrt distance + temporal * distance ^ (1 / 3 : ℝ) + exchange * distance

theorem powerModulus_tendsto_zero (spatial temporal exchange : ℝ) :
    Tendsto (powerModulus spatial temporal exchange) (𝓝 0) (𝓝 0) := by
  have h : Continuous (powerModulus spatial temporal exchange) :=
    (((continuous_const (y := spatial)).mul Real.continuous_sqrt).add
      ((continuous_const (y := temporal)).mul
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 3)))).add
      ((continuous_const (y := exchange)).mul continuous_id)
  have atZero : powerModulus spatial temporal exchange 0 = 0 := by
    simp [powerModulus]
  have tends : Tendsto (powerModulus spatial temporal exchange)
      (𝓝 0) (𝓝 (powerModulus spatial temporal exchange 0)) := h.continuousAt
  rwa [atZero] at tends

/-- On compact space-time, a uniform bound and a shared decaying modulus
give compact closure in the uniform topology. Apply this to continuous
time reconstructions, with bounds independent of both mesh parameters. -/
theorem tail_family_compact_closure {Domain : Type*} [MetricSpace Domain] [CompactSpace Domain]
    (family : ℕ → Domain →ᵇ ℝ) (inventoryCap : ℝ) (modulus : ℝ → ℝ)
    (small : Tendsto modulus (𝓝 0) (𝓝 0))
    (rangeBound : ∀ n x, family n x ∈ Icc 0 inventoryCap)
    (distanceBound : ∀ n x y, dist (family n x) (family n y) ≤ modulus (dist x y)) :
    IsCompact (closure (Set.range family)) := by
  refine BoundedContinuousFunction.arzela_ascoli (Icc 0 inventoryCap) isCompact_Icc
    (Set.range family) ?_ ?_
  · intro f x member
    obtain ⟨n, rfl⟩ := member
    exact rangeBound n x
  · apply Metric.equicontinuous_of_continuity_modulus modulus small
    intro x y f
    obtain ⟨f, n, rfl⟩ := f
    exact distanceBound n x y

/-- Scalar tail compactness yields an actual uniform subsequence. The
identity and uniqueness of a dynamical weak entropy limit require separate
work, as does strict separation of a front threshold. -/
theorem tail_family_uniform_subsequence {Domain : Type*} [MetricSpace Domain] [CompactSpace Domain]
    (family : ℕ → Domain →ᵇ ℝ) (inventoryCap : ℝ) (modulus : ℝ → ℝ)
    (small : Tendsto modulus (𝓝 0) (𝓝 0))
    (rangeBound : ∀ n x, family n x ∈ Icc 0 inventoryCap)
    (distanceBound : ∀ n x y, dist (family n x) (family n y) ≤ modulus (dist x y)) :
    ∃ (limit : Domain →ᵇ ℝ) (index : ℕ → ℕ), StrictMono index ∧
      TendstoUniformly (fun n => (family (index n) : Domain → ℝ)) limit atTop := by
  have compact := tail_family_compact_closure family inventoryCap modulus small rangeBound distanceBound
  have members : ∀ n, family n ∈ closure (Set.range family) := fun n => subset_closure (mem_range_self n)
  obtain ⟨limit, _, index, increasing, converges⟩ := compact.isSeqCompact members
  exact ⟨limit, index, increasing, BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp converges⟩

/-- Direct route from componentwise spatial and temporal moduli to a
uniform subsequence. A compact space-time rectangle with the maximum
metric has both coordinate maps nonexpanding. The same argument applies
to other compact observation domains with these coordinate bounds. -/
theorem uniform_subsequence_of_hydraulic_moduli
    {Domain : Type*} [MetricSpace Domain] [CompactSpace Domain]
    (family : ℕ → Domain →ᵇ ℝ) (east clock : Domain → ℝ)
    (inventoryCap spatial temporal exchange : ℝ)
    (spatialNonnegative : 0 ≤ spatial) (temporalNonnegative : 0 ≤ temporal)
    (exchangeNonnegative : 0 ≤ exchange)
    (rangeBound : ∀ n x, family n x ∈ Icc 0 inventoryCap)
    (eastNonexpanding : ∀ x y, |east x - east y| ≤ dist x y)
    (clockNonexpanding : ∀ x y, |clock x - clock y| ≤ dist x y)
    (splitBound : ∀ n x y, dist (family n x) (family n y) ≤
      spatial * Real.sqrt |east x - east y| +
        temporal * |clock x - clock y| ^ (1 / 3 : ℝ) + exchange * |clock x - clock y|) :
    ∃ (limit : Domain →ᵇ ℝ) (index : ℕ → ℕ), StrictMono index ∧
      TendstoUniformly (fun n => (family (index n) : Domain → ℝ)) limit atTop := by
  refine tail_family_uniform_subsequence family inventoryCap
    (powerModulus spatial temporal exchange) (powerModulus_tendsto_zero _ _ _) rangeBound ?_
  intro n x y
  refine (splitBound n x y).trans ?_
  unfold powerModulus
  refine add_le_add (add_le_add ?_ ?_) (mul_le_mul_of_nonneg_left (clockNonexpanding x y) exchangeNonnegative)
  · exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (eastNonexpanding x y)) spatialNonnegative
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) (clockNonexpanding x y) (by norm_num)) temporalNonnegative

end GeoLean.Numerics.WaterTailModulus
