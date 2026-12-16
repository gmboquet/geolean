import GeoLean.Numerics.ConservativeGeneratorShift
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Limits of conservative uniformization mixtures

Entrywise limits of nonnegative finite mixtures preserve the limiting
column mass. For Poisson weights the mass is one, and the entries of a
mixture of stochastic powers converge by comparison. Identification of
this kernel with an actual time propagator is a separate premise about
the differential model and its solution.
-/

namespace GeoLean.Numerics.ConservativeUniformization

open Filter ConservativeCompartmentSeries ConservativeInputSupport ConservativeGeneratorShift
open scoped BigOperators Topology

section FiniteColumns

variable {Cell : Type*} [Fintype Cell]

def partialMixture (columns : ℕ → Cell → Cell → ℝ) (weight : ℕ → ℝ)
    (count : ℕ) (i j : Cell) : ℝ :=
  ∑ k ∈ Finset.range count, weight k * columns k i j

theorem partialMixture_nonnegative (columns : ℕ → Cell → Cell → ℝ) (weight : ℕ → ℝ)
    (positive : ∀ k i j, 0 ≤ columns k i j) (weights : ∀ k, 0 ≤ weight k)
    (count : ℕ) (i j : Cell) :
    0 ≤ partialMixture columns weight count i j := by
  unfold partialMixture
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (weights k) (positive k i j))

theorem partialMixture_column_sum (columns : ℕ → Cell → Cell → ℝ) (weight : ℕ → ℝ)
    (conserved : ∀ k j, (∑ i, columns k i j) = 1) (count : ℕ) (j : Cell) :
    (∑ i, partialMixture columns weight count i j) = ∑ k ∈ Finset.range count, weight k := by
  unfold partialMixture
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Finset.mul_sum, conserved k j, mul_one]

/-- Finite sums of limit entries commute with the entrywise limit. Every
    retained count may have a column mass below one. -/
theorem mixture_limit_columns (columns : ℕ → Cell → Cell → ℝ) (weight : ℕ → ℝ)
    (kernel : Cell → Cell → ℝ) (mass : ℝ)
    (positive : ∀ k i j, 0 ≤ columns k i j)
    (conserved : ∀ k j, (∑ i, columns k i j) = 1)
    (weights : ∀ k, 0 ≤ weight k)
    (total : Tendsto (fun count => ∑ k ∈ Finset.range count, weight k) atTop (𝓝 mass))
    (entrywise : ∀ i j, Tendsto (fun count => partialMixture columns weight count i j) atTop
      (𝓝 (kernel i j))) :
    (∀ i j, 0 ≤ kernel i j) ∧ (∀ j, (∑ i, kernel i j) = mass) := by
  constructor
  · intro i j
    have zeroLimit : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' zeroLimit (entrywise i j)
      (fun count => partialMixture_nonnegative columns weight positive weights count i j)
  · intro j
    have sumLimit : Tendsto (fun count => ∑ i, partialMixture columns weight count i j)
        atTop (𝓝 (∑ i, kernel i j)) :=
      tendsto_finset_sum Finset.univ (fun i _ => entrywise i j)
    have massLimit : Tendsto (fun count => ∑ k ∈ Finset.range count, weight k)
        atTop (𝓝 (∑ i, kernel i j)) := by
      simpa only [partialMixture_column_sum columns weight conserved] using sumLimit
    exact tendsto_nhds_unique massLimit total

/-- The nonnegative common column mass bounds the signed operator norm.
    This also applies to a remainder kernel after any finite truncation. -/
theorem transition_l1_le_column_mass (kernel : Cell → Cell → ℝ) (state : Cell → ℝ) (mass : ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (columns : ∀ j, (∑ i, kernel i j) = mass) :
    (∑ i, |transition kernel state i|) ≤ mass * ∑ j, |state j| := by
  calc
    _ ≤ ∑ i, ∑ j, kernel i j * |state j| := by
      apply Finset.sum_le_sum
      intro i _
      unfold transition
      exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
        (Finset.sum_congr rfl (fun j _ => by rw [abs_mul, abs_of_nonneg (positive i j)]))
    _ = _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul, columns j]

/-- The standard unit-column contraction controls the difference of two
    signed states passed through one and the same propagator. -/
theorem transition_l1_nonexpansive (kernel : Cell → Cell → ℝ) (first second : Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (columns : ∀ j, (∑ i, kernel i j) = 1) :
    (∑ i, |transition kernel first i - transition kernel second i|) ≤
      ∑ i, |first i - second i| := by
  simpa only [transition, mul_sub, Finset.sum_sub_distrib] using
    transition_l1_contraction kernel (fun i => first i - second i) positive columns

end FiniteColumns

noncomputable def poissonWeight (mean : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-mean) * (mean ^ k / (k.factorial : ℝ))

theorem poissonWeight_nonnegative {mean : ℝ} (meanNonnegative : 0 ≤ mean) (k : ℕ) :
    0 ≤ poissonWeight mean k := by
  unfold poissonWeight
  exact mul_nonneg (Real.exp_pos _).le
    (div_nonneg (pow_nonneg meanNonnegative _) (Nat.cast_nonneg _))

/-- The normalized mass follows from the real exponential series. The
    nonnegative-mean premise is only needed for positivity of the weights. -/
theorem poissonWeight_hasSum_one (mean : ℝ) : HasSum (poissonWeight mean) 1 := by
  have exponential : HasSum (fun k : ℕ => mean ^ k / (k.factorial : ℝ)) (Real.exp mean) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ℝ mean
  have scaled := exponential.mul_left (Real.exp (-mean))
  simpa only [poissonWeight, ← Real.exp_add, neg_add_cancel, Real.exp_zero] using scaled

section KernelPowers

variable {Cell : Type*} [Fintype Cell] [DecidableEq Cell]

def unitColumn (j i : Cell) : ℝ :=
  if i = j then 1 else 0

theorem unitColumn_nonnegative (j i : Cell) : 0 ≤ unitColumn j i := by
  unfold unitColumn
  split <;> norm_num

theorem unitColumn_sum (j : Cell) : (∑ i, unitColumn j i) = 1 := by
  simp only [unitColumn, Finset.sum_ite_eq', Finset.mem_univ, if_true]

def powerColumn (kernel : Cell → Cell → ℝ) (k : ℕ) (i j : Cell) : ℝ :=
  iterate kernel (unitColumn j) (fun _ => 0) k i

theorem powerColumn_nonnegative (kernel : Cell → Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (k : ℕ) (i j : Cell) :
    0 ≤ powerColumn kernel k i j :=
  iterate_nonnegative kernel (unitColumn j) (fun _ => 0) positive
    (unitColumn_nonnegative j) (fun _ => le_rfl) k i

theorem powerColumn_sum (kernel : Cell → Cell → ℝ)
    (conserved : ∀ j, (∑ i, kernel i j) = 1) (k : ℕ) (j : Cell) :
    (∑ i, powerColumn kernel k i j) = 1 := by
  simpa only [powerColumn, unitColumn_sum, Finset.sum_const_zero, mul_zero, add_zero] using
    iterate_inventory kernel (unitColumn j) (fun _ => 0) conserved k

theorem powerColumn_le_one (kernel : Cell → Cell → ℝ)
    (positive : ∀ i j, 0 ≤ kernel i j) (conserved : ∀ j, (∑ i, kernel i j) = 1)
    (k : ℕ) (i j : Cell) :
    powerColumn kernel k i j ≤ 1 :=
  (Finset.single_le_sum (fun a _ => powerColumn_nonnegative kernel positive k a j)
    (Finset.mem_univ i)).trans_eq (powerColumn_sum kernel conserved k j)

noncomputable def poissonKernel (kernel : Cell → Cell → ℝ) (mean : ℝ) (i j : Cell) : ℝ :=
  ∑' k : ℕ, poissonWeight mean k * powerColumn kernel k i j

/-- Comparison with the normalized Poisson weights establishes summability
    for each entry without a separate matrix convergence premise. -/
theorem weighted_power_summable (kernel : Cell → Cell → ℝ) {mean : ℝ}
    (meanNonnegative : 0 ≤ mean) (positive : ∀ i j, 0 ≤ kernel i j)
    (conserved : ∀ j, (∑ i, kernel i j) = 1) (i j : Cell) :
    Summable (fun k => poissonWeight mean k * powerColumn kernel k i j) := by
  apply Summable.of_nonneg_of_le _ _ (poissonWeight_hasSum_one mean).summable
  · intro k
    exact mul_nonneg (poissonWeight_nonnegative meanNonnegative k)
      (powerColumn_nonnegative kernel positive k i j)
  · intro k
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (powerColumn_le_one kernel positive conserved k i j)
      (poissonWeight_nonnegative meanNonnegative k)

theorem poissonKernel_entrywise (kernel : Cell → Cell → ℝ) {mean : ℝ}
    (meanNonnegative : 0 ≤ mean) (positive : ∀ i j, 0 ≤ kernel i j)
    (conserved : ∀ j, (∑ i, kernel i j) = 1) (i j : Cell) :
    Tendsto (fun count => partialMixture (powerColumn kernel) (poissonWeight mean) count i j)
      atTop (𝓝 (poissonKernel kernel mean i j)) :=
  (weighted_power_summable kernel meanNonnegative positive conserved i j).hasSum.tendsto_sum_nat

theorem poissonKernel_columns (kernel : Cell → Cell → ℝ) {mean : ℝ}
    (meanNonnegative : 0 ≤ mean) (positive : ∀ i j, 0 ≤ kernel i j)
    (conserved : ∀ j, (∑ i, kernel i j) = 1) :
    (∀ i j, 0 ≤ poissonKernel kernel mean i j) ∧ (∀ j, ∑ i, poissonKernel kernel mean i j = 1) :=
  mixture_limit_columns (powerColumn kernel) (poissonWeight mean) (poissonKernel kernel mean) 1
    (powerColumn_nonnegative kernel positive) (powerColumn_sum kernel conserved)
    (poissonWeight_nonnegative meanNonnegative) (poissonWeight_hasSum_one mean).tendsto_sum_nat
    (poissonKernel_entrywise kernel meanNonnegative positive conserved)

/-- The omitted entries have exactly the omitted probability in each column.
    The norm bound applies to truncation for an arbitrary signed input. -/
theorem poissonKernel_remainder_l1 (kernel : Cell → Cell → ℝ) {mean : ℝ}
    (meanNonnegative : 0 ≤ mean) (positive : ∀ i j, 0 ≤ kernel i j)
    (conserved : ∀ j, (∑ i, kernel i j) = 1) (state : Cell → ℝ) (count : ℕ) :
    (∑ i, |transition (poissonKernel kernel mean) state i -
      transition (partialMixture (powerColumn kernel) (poissonWeight mean) count) state i|) ≤
        (1 - ∑ k ∈ Finset.range count, poissonWeight mean k) * ∑ i, |state i| := by
  let retained := partialMixture (powerColumn kernel) (poissonWeight mean) count
  let remainder := fun i j => poissonKernel kernel mean i j - retained i j
  have positiveRemainder (i j : Cell) : 0 ≤ remainder i j := by
    apply sub_nonneg.mpr
    exact (weighted_power_summable kernel meanNonnegative positive conserved i j).sum_le_tsum
      (Finset.range count) (fun k _ => mul_nonneg (poissonWeight_nonnegative meanNonnegative k)
        (powerColumn_nonnegative kernel positive k i j))
  have remainingMass (j : Cell) :
      (∑ i, remainder i j) = 1 - ∑ k ∈ Finset.range count, poissonWeight mean k := by
    change (∑ i, (poissonKernel kernel mean i j - retained i j)) = _
    rw [Finset.sum_sub_distrib, (poissonKernel_columns kernel meanNonnegative positive conserved).2 j]
    exact congrArg (fun mass : ℝ => 1 - mass)
      (partialMixture_column_sum (powerColumn kernel) (poissonWeight mean) (powerColumn_sum kernel conserved) count j)
  have translated (i : Cell) : transition remainder state i =
      transition (poissonKernel kernel mean) state i - transition retained state i := by
    simp only [transition, remainder, sub_mul, Finset.sum_sub_distrib]
  simpa only [translated] using
    transition_l1_le_column_mass remainder state _ positiveRemainder remainingMass

/-- A separately identified model propagator inherits the stochastic and
    contraction properties of the entrywise limit of its authorized series. -/
theorem generator_propagator_of_entrywise_limit
    (matrix actual : Cell → Cell → ℝ) (step mean : ℝ)
    (stepNonnegative : 0 ≤ step) (meanNonnegative : 0 ≤ mean)
    (offDiagonal : ∀ i j, i ≠ j → 0 ≤ matrix i j)
    (diagonal : ∀ j, 0 ≤ 1 + step * matrix j j)
    (conserved : ∀ j, (∑ i, matrix i j) = 0)
    (correspondence : ∀ i j,
      Tendsto (fun count => partialMixture (powerColumn (shiftedTransition matrix step))
        (poissonWeight mean) count i j) atTop (𝓝 (actual i j))) :
    (∀ i j, 0 ≤ actual i j) ∧ (∀ j, (∑ i, actual i j) = 1) ∧
      (∀ first second, (∑ i, |transition actual first i - transition actual second i|) ≤
        ∑ i, |first i - second i|) := by
  let transitionKernel := shiftedTransition matrix step
  have positive := shiftedTransition_nonnegative matrix step stepNonnegative offDiagonal diagonal
  have columns := shiftedTransition_column_sum matrix step conserved
  have properties := mixture_limit_columns (powerColumn transitionKernel) (poissonWeight mean) actual 1
    (powerColumn_nonnegative transitionKernel positive) (powerColumn_sum transitionKernel columns)
    (poissonWeight_nonnegative meanNonnegative) (poissonWeight_hasSum_one mean).tendsto_sum_nat correspondence
  exact ⟨properties.1, properties.2,
    fun first second => transition_l1_nonexpansive actual first second properties.1 properties.2⟩

/-- Series identification alone suffices for the actual controlled
    propagator. Entrywise convergence is obtained within the theorem. -/
theorem generator_propagator_of_series
    (matrix actual : Cell → Cell → ℝ) (step mean : ℝ)
    (stepNonnegative : 0 ≤ step) (meanNonnegative : 0 ≤ mean)
    (offDiagonal : ∀ i j, i ≠ j → 0 ≤ matrix i j)
    (diagonal : ∀ j, 0 ≤ 1 + step * matrix j j)
    (conserved : ∀ j, (∑ i, matrix i j) = 0)
    (correspondence : ∀ i j, actual i j = poissonKernel (shiftedTransition matrix step) mean i j) :
    (∀ i j, 0 ≤ actual i j) ∧ (∀ j, (∑ i, actual i j) = 1) ∧
      (∀ first second, (∑ i, |transition actual first i - transition actual second i|) ≤
        ∑ i, |first i - second i|) := by
  apply generator_propagator_of_entrywise_limit matrix actual step mean stepNonnegative meanNonnegative
    offDiagonal diagonal conserved
  intro i j
  rw [correspondence i j]
  exact poissonKernel_entrywise (shiftedTransition matrix step) meanNonnegative
    (shiftedTransition_nonnegative matrix step stepNonnegative offDiagonal diagonal)
    (shiftedTransition_column_sum matrix step conserved) i j

end KernelPowers
end GeoLean.Numerics.ConservativeUniformization
