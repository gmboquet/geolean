import FixedBernoulliTail

namespace GeoLean.FixedBernoulliDirectCoverage

open MeasureTheory
open GeoLean.Procedure

private theorem simultaneous_success {n : ℕ} {q numerical : ℝ} (θ : GeoLean.Bernoulli.Parameter)
    (a b radius mean δ : ℝ)
    (coverage : ∀ trace : Trace n q numerical, (GeoLean.Bernoulli.law n θ).real {ω | ¬
      (intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω)} ≤ δ) :
    1 - δ ≤ (GeoLean.Bernoulli.law n θ).real {ω | ∀ trace : Trace n q numerical,
      intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω} := by
  classical
  let success : Set (Fin n → Bool) := {ω | ∀ trace : Trace n q numerical,
    intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω}
  have complement : successᶜ = {ω | ∃ trace : Trace n q numerical, ¬
      (intervalLower trace a radius ω ≤ mean ∧ mean ≤ intervalUpper trace b radius ω)} := by
    ext ω
    exact not_forall
  apply GeoLean.Analysis.coverage_probability_of_failure_bound _ success (Set.toFinite success).measurableSet
  rw [complement]
  exact simultaneous_of_uniform _ a b radius mean δ coverage

theorem success_16 (θ : GeoLean.Bernoulli.Parameter) :
    (2 / 3 : ℝ) ≤ (GeoLean.Bernoulli.law 16 θ).real {ω | ∀ trace : Trace 16 (1/2) (1/4),
      intervalLower trace 0 (1/8) ω ≤ θ.val * (1/2) ∧
      θ.val * (1/2) ≤ intervalUpper trace (1/2) (1/8) ω} := by
  simpa only [show (1 - 1 / 3 : ℝ) = 2 / 3 by norm_num] using
    simultaneous_success θ 0 (1/2) (1/8) (θ.val * (1/2)) (1/3)
      (GeoLean.FixedBernoulliTail.coverage θ)

theorem success_10000 (θ : GeoLean.Bernoulli.Parameter) :
    (99 / 100 : ℝ) ≤ (GeoLean.Bernoulli.law 10000 θ).real {ω | ∀ trace : Trace 10000 (1/2) (1/500),
      intervalLower trace 0 (407/50000) ω ≤ θ.val * (1/2) ∧
      θ.val * (1/2) ≤ intervalUpper trace (1/2) (407/50000) ω} := by
  simpa only [show (1 - 1 / 100 : ℝ) = 99 / 100 by norm_num] using
    simultaneous_success θ 0 (1/2) (407/50000) (θ.val * (1/2)) (1/100)
      (GeoLean.FixedBernoulliTail.reference_coverage θ)

#print axioms success_16
#print axioms success_10000

end GeoLean.FixedBernoulliDirectCoverage
