import GeoLean.Statistics.ZamoNaveauCRPSQuantileTheory

/-!
# Zamo and Naveau (2018), regular ensemble below the terminal level

The regular empirical CDF is dominated by the population CDF before the
terminal adjusted level. This restriction is essential: the terminal member
can make the empirical CDF jump to one, as `regular_ensemble_upper_tail`
shows. The argument uses only threshold counts and the generalized-inverse
characterization, so probability masses and tied quantiles are allowed.
-/

namespace GeoLean.Statistics.ZamoNaveauCRPSQuantileTheory

open MeasureTheory Set
open ContinuousRankedProbabilityScore QuantileEnsembleCRPS
open scoped BigOperators

noncomputable section

/-- Before the terminal adjusted level, the regular ensemble CDF is at most
the population CDF. No claim is made at or after that terminal level. -/
theorem regular_ensemble_pre_terminal (n : ℕ) (hn : 0 < n) (F : Measure ℝ)
    [IsProbabilityMeasure F] (t : ℝ) (ht : cdf F t < finalRegularLevel n) :
    cdf (SquaredFeatureScore.ensemble (regularEnsemble n F)) t ≤ cdf F t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hcdf : 0 ≤ cdf F t := by
    change 0 ≤ F.real (Iic t)
    rw [← ProbabilityTheory.cdf_eq_real F t]
    exact ProbabilityTheory.cdf_nonneg F t
  have hmap : Set.MapsTo (fun i : Fin n => i.val)
      (↑(Finset.univ.filter fun i => regularEnsemble n F i ≤ t) : Set (Fin n))
      (↑(Finset.Iio (Nat.floor ((n : ℝ) * cdf F t))) : Set ℕ) := by
    intro i hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hi
    simp only [Finset.coe_Iio, Set.mem_Iio]
    have hlevel : regularLevel i ≤ cdf F t := by
      change regularLevel i ≤ F.real (Iic t)
      rw [← ProbabilityTheory.cdf_eq_real F t]
      apply (RealLawQuantile.quantile_le_iff F _ (regular_level_interior i).1
        (regular_level_interior i).2 t).1
      exact hi
    have hnonfinal : i.val + 1 < n := by
      by_contra h
      have heq : i.val + 1 = n := by
        have := i.isLt
        omega
      have hfinal : finalRegularLevel n ≤ cdf F t := by
        rw [← regular_level_final i heq]
        exact hlevel
      exact (not_le_of_gt ht) hfinal
    have hratio : ((i.val : ℝ) + 1) / n ≤ cdf F t := by
      rwa [← regular_level_nonfinal i hnonfinal]
    have hifloor : i.val + 1 ≤ Nat.floor ((n : ℝ) * cdf F t) := by
      apply Nat.le_floor
      have hmul := (div_le_iff₀ hn').1 hratio
      push_cast
      nlinarith [hmul]
    omega
  have hcard : (Finset.univ.filter fun i => regularEnsemble n F i ≤ t).card ≤
      Nat.floor ((n : ℝ) * cdf F t) := by
    have h := Finset.card_le_card_of_injOn (fun i : Fin n => i.val) hmap
      (fun a _ b _ hab => Fin.ext hab)
    simpa using h
  rw [ensemble_cdf_count]
  apply (div_le_iff₀ hn').2
  calc
    ((Finset.univ.filter fun i => regularEnsemble n F i ≤ t).card : ℝ) ≤
        (Nat.floor ((n : ℝ) * cdf F t) : ℝ) := by exact_mod_cast hcard
    _ ≤ (n : ℝ) * cdf F t := Nat.floor_le (mul_nonneg hn'.le hcdf)
    _ = cdf F t * n := mul_comm _ _

end

end GeoLean.Statistics.ZamoNaveauCRPSQuantileTheory
