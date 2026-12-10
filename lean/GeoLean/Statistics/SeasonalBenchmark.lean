import GeoLean.Statistics.ForecastEfficiency

/-!
# Mean benchmarks on a finite seasonal partition

The benchmark at a sample is the mean of observations with the same
seasonal label. The results use the same data to construct and score
the benchmark. No assumptions are needed on unoccupied groups.
-/

namespace GeoLean.Statistics.SeasonalBenchmark

open ForecastEfficiency
open scoped BigOperators

variable {Index Group : Type*} [Fintype Index] [Fintype Group] [DecidableEq Group]

noncomputable def meanOn (samples : Finset Index) (observation : Index → ℝ) : ℝ :=
  (∑ i ∈ samples, observation i) / samples.card

omit [Fintype Index] in
theorem sum_sub_meanOn (samples : Finset Index) (observation : Index → ℝ) :
    (∑ i ∈ samples, (observation i - meanOn samples observation)) = 0 := by
  by_cases h : samples.card = 0
  · rw [Finset.card_eq_zero.mp h, Finset.sum_empty]
  · have hcard : (samples.card : ℝ) ≠ 0 := by exact_mod_cast h
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, meanOn]
    field_simp [hcard]
    ring

noncomputable def profile (season : Index → Group) (observation : Index → ℝ) (group : Group) : ℝ :=
  meanOn (Finset.univ.filter fun i => season i = group) observation

noncomputable def prediction (season : Index → Group) (observation : Index → ℝ) (i : Index) : ℝ :=
  profile season observation (season i)

/-- The within-group residual is orthogonal to any profile constant
on the same partition, including the seasonal adjustment to the mean. -/
theorem seasonal_orthogonality (season : Index → Group) (observation : Index → ℝ)
    (coefficient : Group → ℝ) :
    (∑ i, (observation i - prediction season observation i) * coefficient (season i)) = 0 := by
  rw [← Finset.sum_fiberwise Finset.univ season]
  apply Finset.sum_eq_zero
  intro group _
  calc
    _ = ∑ i ∈ Finset.univ.filter (fun i => season i = group),
          (observation i - profile season observation group) * coefficient group := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [prediction, (Finset.mem_filter.1 hi).2]
    _ = 0 := by rw [← Finset.sum_mul, profile, sum_sub_meanOn, zero_mul]

/-- Squared error relative to a seasonal profile splits into the error
of the seasonal mean and the squared displacement from that mean. -/
theorem profile_error_partition (season : Index → Group) (observation : Index → ℝ)
    (alternative : Group → ℝ) :
    mse (fun i => alternative (season i)) observation =
      mse (prediction season observation) observation +
        mse (fun i => alternative (season i)) (prediction season observation) := by
  have hsum : (∑ i, (alternative (season i) - observation i) ^ 2) =
      (∑ i, (prediction season observation i - observation i) ^ 2) +
      ∑ i, (alternative (season i) - prediction season observation i) ^ 2 := by
    calc
      _ = ∑ i, ((prediction season observation i - observation i) ^ 2 +
            (alternative (season i) - prediction season observation i) ^ 2 -
            2 * ((observation i - prediction season observation i) *
              (alternative (season i) - profile season observation (season i)))) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold prediction
        ring
      _ = _ := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          seasonal_orthogonality season observation (fun g => alternative g - profile season observation g)]
        ring
  simp only [mse, Fintype.expect_eq_sum_div_card]
  rw [hsum, add_div]

theorem variance_partition (season : Index → Group) (observation : Index → ℝ) :
    variance observation =
      mse (prediction season observation) observation +
        mse (fun _ => mean observation) (prediction season observation) := by
  have hbase : variance observation = mse (fun _ => mean observation) observation := by
    unfold variance mse
    apply Finset.expect_congr rfl
    intro i _
    ring
  rw [hbase]
  exact profile_error_partition season observation (fun _ => mean observation)

noncomputable def skill (simulation benchmark observation : Index → ℝ) : ℝ :=
  1 - mse simulation observation / mse benchmark observation

theorem skill_eq_zero_iff (simulation benchmark observation : Index → ℝ)
    (h : 0 < mse benchmark observation) :
    skill simulation benchmark observation = 0 ↔
      mse simulation observation = mse benchmark observation := by
  rw [skill, sub_eq_zero, eq_comm, div_eq_iff h.ne', one_mul]

theorem skill_eq_rescaled_nse (simulation benchmark observation : Index → ℝ)
    (hvar : 0 < variance observation) (hbench : 0 < mse benchmark observation) :
    skill simulation benchmark observation =
      (nse simulation observation - nse benchmark observation) / (1 - nse benchmark observation) := by
  unfold skill nse
  simp only [sub_sub_cancel]
  field_simp [hvar.ne', hbench.ne']
  ring

theorem seasonal_skill_le_nse (season : Index → Group) (simulation observation : Index → ℝ)
    (hseasonal : 0 < mse (prediction season observation) observation) :
    skill simulation (prediction season observation) observation ≤ nse simulation observation := by
  have hn (a b : Index → ℝ) : 0 ≤ mse a b :=
    Finset.expect_nonneg (fun i _ => sq_nonneg (a i - b i))
  have hv : mse (prediction season observation) observation ≤ variance observation := by
    rw [variance_partition season observation]
    exact le_add_of_nonneg_right (hn _ _)
  exact sub_le_sub_left (div_le_div_of_nonneg_left (hn _ _) hseasonal hv) 1

end GeoLean.Statistics.SeasonalBenchmark
