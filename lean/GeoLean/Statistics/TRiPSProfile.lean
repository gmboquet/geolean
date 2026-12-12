import Mathlib

/-!
# Explicit prerequisites for the one-degree-of-freedom profile rule

The acceptance predicate uses the strict inequality printed in the source.
The CDF and threshold are parameters with explicit hypotheses; this module does
not construct a numerical chi-square quantile or prove Wilks coverage.
-/

namespace GeoLean.Statistics.TRiPSProfile

/-- Twice the log-likelihood drop used by the profile rule. -/
def profileStatistic (logHat logCandidate : ℝ) : ℝ :=
  2 * (logHat - logCandidate)

/-- Structural prerequisites for a threshold obtained from a one-df CDF. -/
structure OneDegreeProfileThreshold (alpha q : ℝ) (F : ℝ → ℝ) : Type where
  degreesOfFreedom : ℕ
  degreesOfFreedom_eq_one : degreesOfFreedom = 1
  alpha_pos : 0 < alpha
  alpha_lt_one : alpha < 1
  threshold_nonneg : 0 ≤ q
  cdf_threshold : F q = alpha

/-- Acceptance is strict: equality with the threshold is not acceptance. -/
def ProfileAccepts (q logHat logCandidate : ℝ) : Prop :=
  profileStatistic logHat logCandidate < q

/-- The accepted candidate set induced by the strict profile predicate. -/
def profileAcceptanceSet (q logHat : ℝ) : Set ℝ :=
  {logCandidate | ProfileAccepts q logHat logCandidate}

lemma profileStatistic_self (logHat : ℝ) : profileStatistic logHat logHat = 0 := by
  simp [profileStatistic]

lemma profileAccepts_self {q logHat : ℝ} (hq : 0 < q) :
    ProfileAccepts q logHat logHat := by
  simpa [ProfileAccepts, profileStatistic_self] using hq

lemma mem_profileAcceptanceSet (q logHat logCandidate : ℝ) :
    logCandidate ∈ profileAcceptanceSet q logHat ↔
      profileStatistic logHat logCandidate < q := Iff.rfl

lemma not_profileAccepts_of_eq {q logHat logCandidate : ℝ}
    (h : profileStatistic logHat logCandidate = q) :
    ¬ ProfileAccepts q logHat logCandidate := by
  exact (lt_irrefl q) ∘ (h ▸ ·)

/-- Structural nonvacuity only: the identity CDF is not a chi-square CDF. -/
example : OneDegreeProfileThreshold (95 / 100) (95 / 100) id := by
  refine ⟨1, rfl, ?_, ?_, ?_, rfl⟩ <;> norm_num

/-- The fitted candidate is accepted by every positive threshold. -/
example : ProfileAccepts (95 / 100) 3 3 := by
  apply profileAccepts_self
  norm_num

end GeoLean.Statistics.TRiPSProfile
