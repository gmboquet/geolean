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

example : ¬ MeanTailCompatible 15 0 (1/2) (1/8) (1/3) 2 6 := by decide +kernel
example : ¬ MeanTailCompatible 16 0 (1/2) (1/16) (1/3) 2 6 := by decide +kernel
example : ¬ MeanTailCompatible 16 0 1 (1/8) (1/3) 2 6 := by decide +kernel
example : ¬ MeanTailCompatible 16 0 (1/2) (1/8) (1/4) 2 6 := by decide +kernel
example : ¬ MeanTailCompatible 16 0 (1/2) (1/8) (1/3) 3 6 := by decide +kernel
example : ¬ MeanTailCompatible 16 0 (1/2) (1/8) (1/3) 2 5 := by decide +kernel

#print axioms coverage

end GeoLean.FixedBernoulliTail
