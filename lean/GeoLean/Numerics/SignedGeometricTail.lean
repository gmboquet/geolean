import GeoLean.Numerics.ConservativeTailDifference
import GeoLean.Numerics.UniformRefinementTail
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic

/-! The signed limit error from a warranted all-level geometric gap bound.
The gap can be derived from a cumulative weak balance. The bound is
uniform over the admitted support and applies to every future level. -/

namespace GeoLean.Numerics.SignedGeometricTail

open Filter Set Topology

noncomputable def remainder (anchor ratio : ℝ) (n : ℕ) : ℝ :=
  anchor * ratio ^ n / (1 - ratio)

private theorem remainder_succ (anchor : ℝ) {ratio : ℝ} (contracting : ratio < 1) (n : ℕ) :
    remainder anchor ratio (n + 1) = remainder anchor ratio n - anchor * ratio ^ n := by
  unfold remainder
  rw [pow_succ]
  field_simp [(sub_pos.mpr contracting).ne'] <;> ring

private theorem remainder_vanishes (anchor : ℝ) {ratio : ℝ}
    (nonnegative : 0 ≤ ratio) (contracting : ratio < 1) :
    Tendsto (remainder anchor ratio) atTop (𝓝 0) := by
  have powers : Tendsto (fun n : ℕ => ratio ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one nonnegative contracting
  have products : Tendsto (fun n : ℕ => anchor * ratio ^ n) atTop (𝓝 (anchor * 0)) :=
    tendsto_const_nhds.mul powers
  simpa only [remainder, mul_zero, zero_div] using products.div_const (1 - ratio)

/-- Each signed bound propagates independently. The lower gap bound may be
positive and the upper gap bound may be negative. -/
theorem signed_remainder_of_limit (value : ℕ → ℝ) {limit lower upper ratio : ℝ}
    (nonnegative : 0 ≤ ratio) (contracting : ratio < 1)
    (valueLimit : Tendsto value atTop (𝓝 limit))
    (gaps : ∀ n, lower * ratio ^ n ≤ value (n + 1) - value n ∧
      value (n + 1) - value n ≤ upper * ratio ^ n) (n : ℕ) :
    remainder lower ratio n ≤ limit - value n ∧ limit - value n ≤ remainder upper ratio n := by
  have lowerMonotone : Monotone (fun k => value k + remainder lower ratio k) := by
    apply monotone_nat_of_le_succ
    intro k
    change value k + remainder lower ratio k ≤ value (k + 1) + remainder lower ratio (k + 1)
    rw [remainder_succ lower contracting k]
    linarith only [(gaps k).1]
  have upperAntitone : Antitone (fun k => value k + remainder upper ratio k) := by
    apply antitone_nat_of_succ_le
    intro k
    change value (k + 1) + remainder upper ratio (k + 1) ≤ value k + remainder upper ratio k
    rw [remainder_succ upper contracting k]
    linarith only [(gaps k).2]
  have lowerLimit : Tendsto (fun k => value k + remainder lower ratio k) atTop (𝓝 limit) := by
    simpa only [add_zero] using valueLimit.add (remainder_vanishes lower nonnegative contracting)
  have upperLimit : Tendsto (fun k => value k + remainder upper ratio k) atTop (𝓝 limit) := by
    simpa only [add_zero] using valueLimit.add (remainder_vanishes upper nonnegative contracting)
  have lowerBound : value n + remainder lower ratio n ≤ limit :=
    ge_of_tendsto lowerLimit ((eventually_ge_atTop n).mono (fun _ after => lowerMonotone after))
  have upperBound : limit ≤ value n + remainder upper ratio n :=
    le_of_tendsto upperLimit ((eventually_ge_atTop n).mono (fun _ after => upperAntitone after))
  constructor
  · linarith only [lowerBound]
  · linarith only [upperBound]

/-- A geometric enclosure on every signed adjacent gap gives uniform
convergence and an asymmetric bound from each discrete level. Cut can
include both the location and evaluation time. The theorem constructs a
numerical limit and leaves identification of the continuum solution to
consistency and uniqueness evidence. -/
theorem uniform_signed_geometric_limit {Cut : Type*} (family : ℕ → Cut → ℝ)
    {lower upper ratio : ℝ} (nonnegative : 0 ≤ ratio) (contracting : ratio < 1)
    (gaps : ∀ n x, lower * ratio ^ n ≤ family (n + 1) x - family n x ∧
      family (n + 1) x - family n x ≤ upper * ratio ^ n) :
    ∃ limit : Cut → ℝ, TendstoUniformly family limit atTop ∧
      ∀ n x, remainder lower ratio n ≤ limit x - family n x ∧
        limit x - family n x ≤ remainder upper ratio n := by
  let cap := max |lower| |upper|
  have lowerCap : -cap ≤ lower := (neg_le_neg (le_max_left _ _)).trans (neg_abs_le lower)
  have upperCap : upper ≤ cap := (le_abs_self upper).trans (le_max_right _ _)
  have adjacent (x : Cut) (n : ℕ) :
      dist (family n x) (family (n + 1) x) ≤ cap * ratio ^ n := by
    rw [dist_comm, Real.dist_eq, abs_le]
    have powerNonnegative : 0 ≤ ratio ^ n := pow_nonneg nonnegative _
    have left : -(cap * ratio ^ n) ≤ lower * ratio ^ n := by
      simpa only [neg_mul] using mul_le_mul_of_nonneg_right lowerCap powerNonnegative
    exact ⟨left.trans (gaps n x).1,
      (gaps n x).2.trans (mul_le_mul_of_nonneg_right upperCap powerNonnegative)⟩
  let limit : Cut → ℝ := fun x => limUnder atTop (fun n => family n x)
  have pointwise (x : Cut) : Tendsto (fun n => family n x) atTop (𝓝 (limit x)) :=
    (cauchySeq_of_le_geometric ratio cap contracting (adjacent x)).tendsto_limUnder
  refine ⟨limit, ?_, ?_⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro tolerance positive
    obtain ⟨N, smallFrom⟩ :=
      Metric.tendsto_atTop.mp (remainder_vanishes cap nonnegative contracting) tolerance positive
    refine eventually_atTop.mpr ⟨N, fun n hn x => ?_⟩
    have small : |remainder cap ratio n| < tolerance := by
      simpa only [Real.dist_eq, sub_zero] using smallFrom n hn
    have close : dist (family n x) (limit x) ≤ remainder cap ratio n :=
      dist_le_of_le_geometric_of_tendsto ratio cap contracting (adjacent x) (pointwise x) n
    rw [dist_comm]
    exact close.trans_lt ((le_abs_self _).trans_lt small)
  · intro n x
    exact signed_remainder_of_limit (fun k => family k x) nonnegative contracting
      (pointwise x) (fun k => gaps k x) n

/-- Uniform convergence preserves continuous monotone tails and their
closed-support endpoint. Every nonnegative level then has a uniquely
defined first sublevel, even if the threshold is reached on a plateau. -/
theorem uniform_limit_has_first_sublevel {left right level : ℝ}
    {family : ℕ → ℝ → ℝ} {limit : ℝ → ℝ}
    (ordered : left ≤ right) (nonnegativeLevel : 0 ≤ level)
    (convergence : TendstoUniformlyOn family limit atTop (Icc left right))
    (continuous : ∀ n, ContinuousOn (family n) (Icc left right))
    (decreasing : ∀ n, AntitoneOn (family n) (Icc left right))
    (endpointZero : ∀ n, family n right = 0) :
    ContinuousOn limit (Icc left right) ∧ AntitoneOn limit (Icc left right) ∧
      limit right = 0 ∧ ∃! crossing, IsLeast { x ∈ Icc left right | limit x ≤ level } crossing := by
  have limitContinuous := convergence.continuousOn (Eventually.of_forall continuous)
  have limitDecreasing : AntitoneOn limit (Icc left right) := by
    intro x xInside y yInside order
    exact le_of_tendsto_of_tendsto' (convergence.tendsto_at yInside)
      (convergence.tendsto_at xInside) (fun n => decreasing n xInside yInside order)
  have rightInside : right ∈ Icc left right := ⟨ordered, le_rfl⟩
  have rightLimit : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (limit right)) :=
    (convergence.tendsto_at rightInside).congr' (Eventually.of_forall endpointZero)
  have rightZero : limit right = 0 := tendsto_nhds_unique rightLimit tendsto_const_nhds
  have closed : IsClosed { x ∈ Icc left right | limit x ≤ level } :=
    isClosed_Icc.isClosed_le limitContinuous continuousOn_const
  have subset : { x ∈ Icc left right | limit x ≤ level } ⊆ Icc left right := fun _ h => h.1
  have compact := isCompact_Icc.of_isClosed_subset closed subset
  obtain ⟨position, first⟩ := compact.exists_isLeast ⟨right, rightInside, rightZero.trans_le nonnegativeLevel⟩
  exact ⟨limitContinuous, limitDecreasing, rightZero, position, first, fun _ other => other.unique first⟩

/-- Translate the two signed error endpoints into threshold
levels. First sublevels handle threshold plateaus without dividing by a
slope or imposing a Lipschitz inverse at zero depth. -/
theorem signed_threshold_enclosure {domain : Set ℝ} {baseline limit : ℝ → ℝ}
    {lower upper level earliest latest crossing : ℝ}
    (bounded : ∀ x ∈ domain, lower ≤ limit x - baseline x ∧ limit x - baseline x ≤ upper)
    (leftLeast : IsLeast { x ∈ domain | baseline x ≤ level - lower } earliest)
    (rightLeast : IsLeast { x ∈ domain | baseline x ≤ level - upper } latest)
    (limitLeast : IsLeast { x ∈ domain | limit x ≤ level } crossing) :
    earliest ≤ crossing ∧ crossing ≤ latest := by
  have crossingIn : crossing ∈ domain := limitLeast.1.1
  have latestIn : latest ∈ domain := rightLeast.1.1
  have crossingLevel : limit crossing ≤ level := limitLeast.1.2
  have latestLevel : baseline latest ≤ level - upper := rightLeast.1.2
  refine ⟨leftLeast.2 ⟨crossingIn, ?_⟩, limitLeast.2 ⟨latestIn, ?_⟩⟩
  · linarith only [(bounded crossing crossingIn).1, crossingLevel]
  · linarith only [(bounded latest latestIn).2, latestLevel]

/-- When the translated upper threshold is negative, the right domain
endpoint remains valid even if the baseline has a zero plateau. -/
theorem signed_threshold_enclosure_at_domain_end {domain : Set ℝ} {baseline limit : ℝ → ℝ}
    {lower level earliest endpoint crossing : ℝ}
    (bounded : ∀ x ∈ domain, lower ≤ limit x - baseline x)
    (leftLeast : IsLeast { x ∈ domain | baseline x ≤ level - lower } earliest)
    (limitLeast : IsLeast { x ∈ domain | limit x ≤ level } crossing)
    (endCovers : ∀ x ∈ domain, x ≤ endpoint) :
    earliest ≤ crossing ∧ crossing ≤ endpoint := by
  have crossingIn : crossing ∈ domain := limitLeast.1.1
  have crossingLevel : limit crossing ≤ level := limitLeast.1.2
  refine ⟨leftLeast.2 ⟨crossingIn, ?_⟩, endCovers crossing crossingIn⟩
  linarith only [bounded crossing crossingIn, crossingLevel]

end GeoLean.Numerics.SignedGeometricTail
