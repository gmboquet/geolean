import GeoLean.Wire.Scientific.Predicates.Concentration

namespace GeoLean.FixedBernoulliTail

open GeoLean.Scientific.Predicates GeoLean.Procedure
open MeasureTheory

private theorem compatible : MeanTailCompatible 16 0 (1/2) (1/8) (1/3) 2 6 := by
  decide +kernel

private def witness : TaylorBound 2 3 6 :=
  (certifyTaylorBound 2 3 6).get (by decide +kernel)

theorem coverage :
    ∀ θ : Bernoulli.Parameter, ∀ trace : Trace 16 (1/2) (1/4),
      (Bernoulli.law 16 θ).real {ω | ¬
        (intervalLower trace 0 (1/8) ω ≤ θ.val * (1/2) ∧
         θ.val * (1/2) ≤ intervalUpper trace (1/2) (1/8) ω)} ≤ (1/3 : ℝ) := by
  apply mean_coverage 16 (by decide) (1/2) 0 (1/2) (1/4) (1/8) (1/3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have exponent : bernoulliExponent 16 0 (1/2) (1/8) = 2 := by decide +kernel
  have bound := compatible.sound witness
  rw [exponent] at bound
  norm_num at bound ⊢
  exact bound

private theorem retainedCompatible :
    MeanTailCompatible 10000 0 (1/2) (407/50000) (1/100) (165649/31250) 200 := by
  decide +kernel

private def retainedWitness : TaylorBound (165649/31250) 20 200 :=
  (certifyTaylorBound (165649/31250) 20 200).get (by decide +kernel)

theorem reference_coverage :
    ∀ θ : Bernoulli.Parameter, ∀ trace : Trace 10000 (1/2) (1/500),
      (Bernoulli.law 10000 θ).real {ω | ¬
        (intervalLower trace 0 (407/50000) ω ≤ θ.val * (1/2) ∧
         θ.val * (1/2) ≤ intervalUpper trace (1/2) (407/50000) ω)} ≤ (1/100 : ℝ) := by
  apply mean_coverage 10000 (by decide) (1/2) 0 (1/2) (1/500) (407/50000) (1/100)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have exponent : bernoulliExponent 10000 0 (1/2) (407/50000) = 165649/31250 := by decide +kernel
  have bound := retainedCompatible.sound retainedWitness
  rw [exponent] at bound
  norm_num at bound ⊢
  exact bound

theorem stale_count_refused : ¬ MeanTailCompatible 15 0 (1/2) (1/8) (1/3) 2 6 := by decide +kernel
theorem stale_radius_refused : ¬ MeanTailCompatible 16 0 (1/2) (1/16) (1/3) 2 6 := by decide +kernel
theorem stale_support_refused : ¬ MeanTailCompatible 16 0 1 (1/8) (1/3) 2 6 := by decide +kernel
theorem tighter_risk_refused : ¬ MeanTailCompatible 16 0 (1/2) (1/8) (1/4) 2 6 := by decide +kernel
theorem foreign_argument_refused : ¬ MeanTailCompatible 16 0 (1/2) (1/8) (1/3) 3 6 := by decide +kernel
theorem insufficient_lower_refused : ¬ MeanTailCompatible 16 0 (1/2) (1/8) (1/3) 2 5 := by decide +kernel

#print axioms coverage
#print axioms reference_coverage
#print axioms stale_count_refused
#print axioms stale_radius_refused
#print axioms stale_support_refused
#print axioms tighter_risk_refused
#print axioms foreign_argument_refused
#print axioms insufficient_lower_refused

end GeoLean.FixedBernoulliTail
