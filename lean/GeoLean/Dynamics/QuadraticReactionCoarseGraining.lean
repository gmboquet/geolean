import GeoLean.Dynamics.QuadraticReactiveTransport

/-! Conservative two-cell reduction of the admitted quadratic reaction. -/
namespace GeoLean.Dynamics.QuadraticReactionCoarseGraining

open GeoLean.Dynamics.QuadraticReactiveTransport

structure Pair (Scalar : Type) where
  left : State Scalar
  right : State Scalar
  deriving DecidableEq

def Pair.mobile {Scalar : Type} [Add Scalar] (pair : Pair Scalar) : Scalar :=
  pair.left.mobile + pair.right.mobile

def Pair.product {Scalar : Type} [Add Scalar] (pair : Pair Scalar) : Scalar :=
  pair.left.product + pair.right.product

def Pair.spread {Scalar : Type} [Sub Scalar] (pair : Pair Scalar) : Scalar :=
  pair.left.mobile - pair.right.mobile

def Pair.averageConcentration {Scalar : Type} [Add Scalar] [Div Scalar] [OfNat Scalar 2]
    (pair : Pair Scalar) : Scalar :=
  (pair.left.concentration + pair.right.concentration) / 2

structure Pair.Equations (reaction : Reaction) (previous after : Pair ℝ) : Prop where
  left : reaction.Equations previous.left.mobile previous.left.product after.left
  right : reaction.Equations previous.right.mobile previous.right.product after.right

noncomputable def reducedBalance (reaction : Reaction) (mobile : ℝ) : ℝ :=
  mobile + (reaction.coefficient : ℝ) / 2 * mobile ^ 2

noncomputable def Pair.closure (reaction : Reaction) (after : Pair ℝ) : ℝ :=
  (reaction.coefficient : ℝ) / 2 * after.spread ^ 2

/-- Exact coarse balance. Averaging and squaring do not commute: the unresolved
squared difference enters the actual resolved sum with the model coefficient. -/
theorem Pair.Equations.mobile_balance {reaction : Reaction} {previous after : Pair ℝ}
    (resolved : Pair.Equations reaction previous after) :
    reducedBalance reaction after.mobile + after.closure reaction = previous.mobile := by
  calc
    _ = reaction.balance after.left.mobile + reaction.balance after.right.mobile := by
      unfold reducedBalance Pair.closure Pair.mobile Pair.spread Reaction.balance
      ring
    _ = _ := by rw [resolved.left.implicit_balance, resolved.right.implicit_balance]; rfl

theorem Pair.Equations.mass_conserved {reaction : Reaction} {previous after : Pair ℝ}
    (resolved : Pair.Equations reaction previous after) :
    after.mobile + after.product = previous.mobile + previous.product := by
  have left := resolved.left.mass_balance
  have right := resolved.right.mass_balance
  unfold State.total at left right
  unfold Pair.mobile Pair.product
  linarith

/-- The exact unresolved difference retains the previous state in a separate
equation. It cannot be inferred from total mobile mass alone. -/
theorem Pair.Equations.spread_memory {reaction : Reaction} {previous after : Pair ℝ}
    (resolved : Pair.Equations reaction previous after) :
    previous.spread = after.spread * (1 + (reaction.coefficient : ℝ) * after.mobile) := by
  simpa only [Pair.spread, Pair.mobile, resolved.left.implicit_balance, resolved.right.implicit_balance] using
    reaction.balance_difference after.left.mobile after.right.mobile

theorem Pair.Equations.spread_contracts {reaction : Reaction} {previous after : Pair ℝ}
    (resolved : Pair.Equations reaction previous after) (valid : reaction.Valid) :
    |after.spread| ≤ |previous.spread| := by
  simpa only [Pair.spread, resolved.left.implicit_balance, resolved.right.implicit_balance] using
    reaction.mass_error_le_balance_error valid resolved.left.mobile_nonnegative resolved.right.mobile_nonnegative

/-- The interval for unresolved closure is centered halfway between zero and
the maximum allowed contribution. Its center and radius coincide. -/
def closureRadius (reaction : Reaction) (originalSpread : ℚ) : ℚ :=
  reaction.coefficient * originalSpread ^ 2 / 4

theorem Pair.Equations.closure_enclosed {reaction : Reaction} {previous after : Pair ℝ}
    (resolved : Pair.Equations reaction previous after) (valid : reaction.Valid)
    {originalSpread : ℚ} (selected_bound : |previous.spread| ≤ (originalSpread : ℝ)) :
    |after.closure reaction - (closureRadius reaction originalSpread : ℝ)| ≤
      (closureRadius reaction originalSpread : ℝ) := by
  have coefficient : 0 ≤ (reaction.coefficient : ℝ) := by
    exact_mod_cast reaction.coefficient_nonnegative valid
  have actualSpread := (resolved.spread_contracts valid).trans selected_bound
  have square : after.spread ^ 2 ≤ (originalSpread : ℝ) ^ 2 := by
    calc
      _ = |after.spread| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) actualSpread 2
  have closure_nonnegative : 0 ≤ after.closure reaction :=
    mul_nonneg (div_nonneg coefficient (by norm_num)) (sq_nonneg _)
  have closure_le : after.closure reaction ≤ 2 * (closureRadius reaction originalSpread : ℝ) := by
    unfold Pair.closure
    calc
      _ ≤ (reaction.coefficient : ℝ) / 2 * (originalSpread : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left square (div_nonneg coefficient (by norm_num))
      _ = _ := by unfold closureRadius; push_cast; ring
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem Pair.Equations.average_reconstructed {reaction : Reaction} {previous after : Pair ℝ}
    (resolved : Pair.Equations reaction previous after) (valid : reaction.Valid) :
    after.averageConcentration = after.mobile / (2 * (reaction.volume : ℝ)) := by
  have volume : 0 < (reaction.volume : ℝ) := by exact_mod_cast valid.2.1
  apply (eq_div_iff (by positivity : (2 * (reaction.volume : ℝ)) ≠ 0)).mpr
  unfold Pair.averageConcentration Pair.mobile
  calc
    _ = (reaction.volume : ℝ) * after.left.concentration +
      (reaction.volume : ℝ) * after.right.concentration := by ring
    _ = _ := by rw [resolved.left.concentration_constraint, resolved.right.concentration_constraint]

#print axioms Pair.Equations.mobile_balance
#print axioms Pair.Equations.mass_conserved
#print axioms Pair.Equations.spread_memory
#print axioms Pair.Equations.spread_contracts
#print axioms Pair.Equations.closure_enclosed
#print axioms Pair.Equations.average_reconstructed

end GeoLean.Dynamics.QuadraticReactionCoarseGraining
