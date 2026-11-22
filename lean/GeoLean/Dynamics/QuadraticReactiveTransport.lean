import GeoLean.FEM.FiniteVolumeTransport

/-! Stiff quadratic reaction with an algebraic concentration variable. -/
namespace GeoLean.Dynamics.QuadraticReactiveTransport

structure Reaction where
  start : ℚ
  finish : ℚ
  volume : ℚ
  rate : ℚ
  deriving DecidableEq

def Reaction.Valid (reaction : Reaction) : Prop :=
  reaction.start < reaction.finish ∧ 0 < reaction.volume ∧ 0 ≤ reaction.rate

instance (reaction : Reaction) : Decidable reaction.Valid := by
  unfold Reaction.Valid
  infer_instance

def Reaction.coefficient (reaction : Reaction) : ℚ :=
  (reaction.finish - reaction.start) * reaction.rate / reaction.volume ^ 2

theorem Reaction.coefficient_nonnegative {reaction : Reaction} (valid : reaction.Valid) :
    0 ≤ reaction.coefficient :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr valid.1.le) valid.2.2) (sq_nonneg _)

noncomputable def Reaction.balance (reaction : Reaction) (mobile : ℝ) : ℝ :=
  mobile + (reaction.coefficient : ℝ) * mobile ^ 2

/-- The eliminated scalar equation still represents backward Euler at the
actual interval and the actual algebraic concentration. -/
theorem Reaction.balance_is_physical (reaction : Reaction) (mobile : ℝ) :
    reaction.balance mobile = mobile + ((reaction.finish : ℝ) - (reaction.start : ℝ)) *
      (reaction.rate : ℝ) * (mobile / (reaction.volume : ℝ)) ^ 2 := by
  unfold Reaction.balance Reaction.coefficient
  push_cast
  rw [div_pow]
  simp only [div_eq_mul_inv]
  ring

theorem Reaction.balance_difference (reaction : Reaction) (first second : ℝ) :
    reaction.balance first - reaction.balance second =
      (first - second) * (1 + (reaction.coefficient : ℝ) * (first + second)) := by
  unfold Reaction.balance
  ring

/-- The monotone implicit reaction is at least as separated as the two
nonnegative trial masses, including when the reaction coefficient is large. -/
theorem Reaction.mass_error_le_balance_error {reaction : Reaction} (valid : reaction.Valid)
    {first second : ℝ} (first_nonnegative : 0 ≤ first) (second_nonnegative : 0 ≤ second) :
    |first - second| ≤ |reaction.balance first - reaction.balance second| := by
  have coefficient : 0 ≤ (reaction.coefficient : ℝ) := by
    exact_mod_cast reaction.coefficient_nonnegative valid
  have gain : 1 ≤ 1 + (reaction.coefficient : ℝ) * (first + second) :=
    le_add_of_nonneg_right (mul_nonneg coefficient (add_nonneg first_nonnegative second_nonnegative))
  rw [reaction.balance_difference, abs_mul, abs_of_nonneg (zero_le_one.trans gain)]
  exact le_mul_of_one_le_right (abs_nonneg _) gain

def Reaction.residual (reaction : Reaction) (before candidate : ℚ) : ℚ :=
  |candidate + reaction.coefficient * candidate ^ 2 - before|

theorem Reaction.residual_bounds_mobile {reaction : Reaction} (valid : reaction.Valid)
    {before candidate : ℚ} (candidate_nonnegative : 0 ≤ candidate)
    {exactMobile : ℝ} (exact_nonnegative : 0 ≤ exactMobile)
    (solves : reaction.balance exactMobile = (before : ℝ)) :
    |(candidate : ℝ) - exactMobile| ≤ (reaction.residual before candidate : ℝ) := by
  have estimate := reaction.mass_error_le_balance_error valid
    (first := (candidate : ℝ)) (second := exactMobile) (by exact_mod_cast candidate_nonnegative)
    exact_nonnegative
  rw [solves] at estimate
  simpa only [Reaction.residual, Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
    Reaction.balance] using estimate

structure State (Scalar : Type) where
  mobile : Scalar
  product : Scalar
  concentration : Scalar
  deriving DecidableEq

def State.total {Scalar : Type} [Add Scalar] (state : State Scalar) : Scalar :=
  state.mobile + state.product

structure Reaction.Equations (reaction : Reaction) (beforeMobile beforeProduct : ℝ)
    (after : State ℝ) : Prop where
  mobile_nonnegative : 0 ≤ after.mobile
  product_nonnegative : 0 ≤ after.product
  concentration_constraint : (reaction.volume : ℝ) * after.concentration = after.mobile
  mass_balance : after.total = beforeMobile + beforeProduct
  implicit_balance : reaction.balance after.mobile = beforeMobile

theorem Reaction.Equations.mobile_le_before {reaction : Reaction} (valid : reaction.Valid)
    {beforeMobile beforeProduct : ℝ} {after : State ℝ}
    (equations : reaction.Equations beforeMobile beforeProduct after) :
    after.mobile ≤ beforeMobile := by
  rw [← equations.implicit_balance]
  unfold Reaction.balance
  have coefficient : 0 ≤ (reaction.coefficient : ℝ) := by
    exact_mod_cast reaction.coefficient_nonnegative valid
  exact le_add_of_nonneg_right (mul_nonneg coefficient (sq_nonneg _))

/-- Every admissible local substep has one nonnegative solution over the real
numbers, even when the actual root is irrational. -/
theorem Reaction.exists_unique {reaction : Reaction} (valid : reaction.Valid)
    {beforeMobile beforeProduct : ℝ} (mobile_nonnegative : 0 ≤ beforeMobile)
    (product_nonnegative : 0 ≤ beforeProduct) :
    ∃! after, reaction.Equations beforeMobile beforeProduct after := by
  have continuous : Continuous reaction.balance := by
    unfold Reaction.balance
    fun_prop
  have coefficient : 0 ≤ (reaction.coefficient : ℝ) := by
    exact_mod_cast reaction.coefficient_nonnegative valid
  have bracket : beforeMobile ∈ Set.Icc (reaction.balance 0) (reaction.balance beforeMobile) := by
    constructor
    · simpa [Reaction.balance] using mobile_nonnegative
    · exact le_add_of_nonneg_right (mul_nonneg coefficient (sq_nonneg _))
  obtain ⟨root, interval, exactRoot⟩ :=
    intermediate_value_Icc mobile_nonnegative continuous.continuousOn bracket
  have volume : 0 < (reaction.volume : ℝ) := by exact_mod_cast valid.2.1
  let after : State ℝ := ⟨root, beforeProduct + (beforeMobile - root), root / (reaction.volume : ℝ)⟩
  have feasible : reaction.Equations beforeMobile beforeProduct after := by
    refine ⟨interval.1, add_nonneg product_nonnegative (sub_nonneg.mpr interval.2), ?_, ?_, exactRoot⟩
    · exact mul_div_cancel₀ _ volume.ne'
    · unfold State.total after
      ring
  refine ⟨after, feasible, fun other equations => ?_⟩
  have mobile_error := reaction.mass_error_le_balance_error valid
    equations.mobile_nonnegative feasible.mobile_nonnegative
  rw [equations.implicit_balance, feasible.implicit_balance, sub_self, abs_zero] at mobile_error
  have mobile : other.mobile = after.mobile :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm mobile_error (abs_nonneg _)))
  have product : other.product = after.product := by
    have balance := equations.mass_balance.trans feasible.mass_balance.symm
    unfold State.total at balance
    linarith
  have concentration : other.concentration = after.concentration := by
    apply mul_left_cancel₀ volume.ne'
    rw [equations.concentration_constraint, feasible.concentration_constraint, mobile]
  cases other
  exact State.mk.injEq _ _ _ _ _ _ |>.mpr ⟨mobile, product, concentration⟩

#print axioms Reaction.balance_is_physical
#print axioms Reaction.mass_error_le_balance_error
#print axioms Reaction.residual_bounds_mobile
#print axioms Reaction.Equations.mobile_le_before
#print axioms Reaction.exists_unique

end GeoLean.Dynamics.QuadraticReactiveTransport
