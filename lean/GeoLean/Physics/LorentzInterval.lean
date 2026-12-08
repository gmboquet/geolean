import Mathlib.Tactic.Ring

/-! Exact 1+1-dimensional special-relativistic interval invariance.

The normalization equation is part of the Lorentz boost definition, not an
extra Lean axiom. The theorem does not formalize Einstein's field equations,
curved spacetime, stress-energy, matter coupling, or a geophysical model.
-/

namespace GeoLean.Physics.LorentzInterval

structure Event where
  ct : ℚ
  x : ℚ
  deriving DecidableEq, Repr

def intervalSquared (event : Event) : ℚ := event.ct ^ 2 - event.x ^ 2

structure Boost where
  gamma : ℚ
  beta : ℚ
  normalized : gamma ^ 2 * (1 - beta ^ 2) = 1

def transform (boost : Boost) (event : Event) : Event :=
  { ct := boost.gamma * (event.ct - boost.beta * event.x)
    x := boost.gamma * (event.x - boost.beta * event.ct) }

theorem interval_invariant (boost : Boost) (event : Event) :
    intervalSquared (transform boost event) = intervalSquared event := by
  calc
    intervalSquared (transform boost event) =
        (boost.gamma ^ 2 * (1 - boost.beta ^ 2)) *
          intervalSquared event := by
            unfold intervalSquared transform
            ring
    _ = intervalSquared event := by rw [boost.normalized]; ring

#print axioms interval_invariant

end GeoLean.Physics.LorentzInterval
