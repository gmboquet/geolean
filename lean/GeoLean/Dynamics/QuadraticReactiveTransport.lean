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

def State.ValidAt (state : State ℚ) (volume : ℚ) : Prop :=
  0 ≤ state.mobile ∧ 0 ≤ state.product ∧ volume * state.concentration = state.mobile

instance (state : State ℚ) (volume : ℚ) : Decidable (state.ValidAt volume) := by
  unfold State.ValidAt
  infer_instance

def Reaction.CandidateValid (reaction : Reaction) (before after : State ℚ) (tolerance : ℚ) : Prop :=
  reaction.Valid ∧ before.ValidAt reaction.volume ∧ after.ValidAt reaction.volume ∧
    after.total = before.total ∧ after.mobile ≤ before.mobile ∧
    reaction.residual before.mobile after.mobile ≤ tolerance

instance (reaction : Reaction) (before after : State ℚ) (tolerance : ℚ) :
    Decidable (reaction.CandidateValid before after tolerance) := by
  unfold Reaction.CandidateValid
  infer_instance

structure CheckedReaction (reaction : Reaction) (before after : State ℚ) (tolerance : ℚ) : Type where
  admitted : reaction.CandidateValid before after tolerance

def CheckedReaction.check (reaction : Reaction) (before after : State ℚ) (tolerance : ℚ) :
    Option (CheckedReaction reaction before after tolerance) :=
  if admissible : reaction.CandidateValid before after tolerance then some ⟨admissible⟩ else none

theorem CheckedReaction.accepts_exact {reaction before after tolerance} :
    (check reaction before after tolerance).isSome = true ↔ reaction.CandidateValid before after tolerance := by
  by_cases admissible : reaction.CandidateValid before after tolerance <;> simp [check, admissible]

/-- Match an admissible local candidate to a real reference with possibly
different initial masses. The algebraic variable uses the same actual volume. -/
theorem CheckedReaction.errors {reaction before after tolerance}
    (checked : CheckedReaction reaction before after tolerance) {prior reference : State ℝ}
    (equations : reaction.Equations prior.mobile prior.product reference)
    {incomingMobile incomingProduct : ℝ}
    (previousMobile : |(before.mobile : ℝ) - prior.mobile| ≤ incomingMobile)
    (previousProduct : |(before.product : ℝ) - prior.product| ≤ incomingProduct) :
    |(after.mobile : ℝ) - reference.mobile| ≤ incomingMobile + (tolerance : ℝ) ∧
    |(after.product : ℝ) - reference.product| ≤ 2 * incomingMobile + incomingProduct + (tolerance : ℝ) ∧
    |(after.concentration : ℝ) - reference.concentration| ≤
      (incomingMobile + (tolerance : ℝ)) / (reaction.volume : ℝ) := by
  obtain ⟨valid, _, candidate, conservation, _, localResidual⟩ := checked.admitted
  have candidate_nonnegative : 0 ≤ (after.mobile : ℝ) := by exact_mod_cast candidate.1
  have coercive := reaction.mass_error_le_balance_error valid candidate_nonnegative equations.mobile_nonnegative
  rw [equations.implicit_balance] at coercive
  have castResidual : (reaction.residual before.mobile after.mobile : ℝ) ≤ (tolerance : ℝ) := by
    exact_mod_cast localResidual
  have actualResidual : |reaction.balance (after.mobile : ℝ) - (before.mobile : ℝ)| ≤ (tolerance : ℝ) := by
    simpa only [Reaction.residual, Rat.cast_abs, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_pow,
      Reaction.balance] using castResidual
  have mobile : |(after.mobile : ℝ) - reference.mobile| ≤ incomingMobile + (tolerance : ℝ) := by
    apply coercive.trans
    rw [show reaction.balance (after.mobile : ℝ) - prior.mobile =
      ((before.mobile : ℝ) - prior.mobile) + (reaction.balance (after.mobile : ℝ) - (before.mobile : ℝ))
      by ring]
    exact (abs_add_le _ _).trans (add_le_add previousMobile actualResidual)
  have conserved : (after.mobile : ℝ) + (after.product : ℝ) =
      (before.mobile : ℝ) + (before.product : ℝ) := by
    exact_mod_cast (show after.mobile + after.product = before.mobile + before.product from conservation)
  have realConservation := equations.mass_balance
  unfold State.total at realConservation
  have productDifference : (after.product : ℝ) - reference.product =
      ((before.mobile : ℝ) - prior.mobile + ((before.product : ℝ) - prior.product)) -
        ((after.mobile : ℝ) - reference.mobile) := by linarith
  have product : |(after.product : ℝ) - reference.product| ≤
      2 * incomingMobile + incomingProduct + (tolerance : ℝ) := by
    rw [productDifference]
    have sum := (abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add previousMobile previousProduct)) mobile)
    linarith only [sum]
  have volume : 0 < (reaction.volume : ℝ) := by exact_mod_cast valid.2.1
  have afterConstraint : (reaction.volume : ℝ) * (after.concentration : ℝ) = (after.mobile : ℝ) := by
    exact_mod_cast candidate.2.2
  have concentrationDifference : (after.concentration : ℝ) - reference.concentration =
      ((after.mobile : ℝ) - reference.mobile) / (reaction.volume : ℝ) := by
    apply (eq_div_iff volume.ne').mpr
    rw [sub_mul, mul_comm _ (reaction.volume : ℝ), mul_comm _ (reaction.volume : ℝ),
      afterConstraint, equations.concentration_constraint]
  refine ⟨mobile, product, ?_⟩
  rw [concentrationDifference, abs_div, abs_of_pos volume]
  exact div_le_div_of_nonneg_right mobile volume.le

open GeoLean.General (SourceIndex)

structure VolumeReset where
  original : SourceIndex
  time : ℚ
  fromVolume : ℚ
  toVolume : ℚ
  deriving DecidableEq

def VolumeReset.Admitted (time before after : ℚ) : Option VolumeReset → Prop
  | none => before = after
  | some event =>
      event.time = time ∧ event.fromVolume = before ∧ event.toVolume = after ∧ before ≠ after

instance (time before after : ℚ) (event : Option VolumeReset) :
    Decidable (VolumeReset.Admitted time before after event) := by
  cases event <;> unfold VolumeReset.Admitted <;> infer_instance

def State.atVolume {Scalar : Type} [Div Scalar] (state : State Scalar) (volume : Scalar) : State Scalar :=
  {state with concentration := state.mobile / volume}

theorem State.atVolume_valid {state : State ℚ} {previousVolume volume : ℚ}
    (previous : state.ValidAt previousVolume) (positive : 0 < volume) :
    (state.atVolume volume).ValidAt volume :=
  ⟨previous.1, previous.2.1, mul_div_cancel₀ _ positive.ne'⟩

def BoundaryValid (time previousVolume : ℚ) (next : Reaction) (reset : Option VolumeReset)
    (previous prepared : State ℚ) : Prop :=
  time = next.start ∧ 0 < previousVolume ∧ 0 < next.volume ∧ previous.ValidAt previousVolume ∧
    VolumeReset.Admitted time previousVolume next.volume reset ∧
    prepared = previous.atVolume next.volume

instance (time previousVolume : ℚ) (next : Reaction) (reset : Option VolumeReset)
    (previous prepared : State ℚ) : Decidable (BoundaryValid time previousVolume next reset previous prepared) := by
  unfold BoundaryValid
  infer_instance

structure CheckedBoundary (time previousVolume : ℚ) (next : Reaction) (reset : Option VolumeReset)
    (previous prepared : State ℚ) : Type where
  admitted : BoundaryValid time previousVolume next reset previous prepared

/-- Only a selected boundary can change the active volume. The prepared
state must carry forward both masses and realize the new concentration. -/
def CheckedBoundary.check (time previousVolume : ℚ) (next : Reaction) (reset : Option VolumeReset)
    (previous prepared : State ℚ) :
    Option (CheckedBoundary time previousVolume next reset previous prepared) :=
  if accepted : BoundaryValid time previousVolume next reset previous prepared then
    some ⟨accepted⟩
  else none

theorem CheckedBoundary.accepts_exact {time previousVolume next reset previous prepared} :
    (check time previousVolume next reset previous prepared).isSome = true ↔
      BoundaryValid time previousVolume next reset previous prepared := by
  by_cases admitted : BoundaryValid time previousVolume next reset previous prepared <;>
    simp [check, admitted]

theorem CheckedBoundary.realizes {time previousVolume next reset previous prepared}
    (boundary : CheckedBoundary time previousVolume next reset previous prepared) :
    prepared.mobile = previous.mobile ∧ prepared.product = previous.product ∧
    prepared.total = previous.total ∧ prepared.ValidAt next.volume := by
  obtain ⟨_, _, positive, old, _, exactState⟩ := boundary.admitted
  rw [exactState]
  exact ⟨rfl, rfl, rfl, previous.atVolume_valid old positive⟩

structure ClockedState where
  time : ℚ
  volume : ℚ
  value : State ℚ
  deriving DecidableEq

structure SubstepSelection where
  original : SourceIndex
  reaction : Reaction
  reset : Option VolumeReset
  tolerance : ℚ

structure SubstepObservation where
  original : SourceIndex
  reaction : Reaction
  reset : Option VolumeReset
  prepared : State ℚ
  after : State ℚ

def SubstepSelection.Matches (selected : SubstepSelection) (observed : SubstepObservation) : Prop :=
  observed.original = selected.original ∧ observed.reaction = selected.reaction ∧ observed.reset = selected.reset

instance (selected : SubstepSelection) (observed : SubstepObservation) :
    Decidable (selected.Matches observed) := by
  unfold SubstepSelection.Matches
  infer_instance

def SubstepSelection.next (selected : SubstepSelection) (observed : SubstepObservation) : ClockedState :=
  ⟨selected.reaction.finish, selected.reaction.volume, observed.after⟩

inductive Failure where
  | foreignSubstep
  | boundaryRejected
  | reactionRejected
  deriving DecidableEq, Repr

structure CheckedSubstep (previous : ClockedState) (selected : SubstepSelection)
    (observed : SubstepObservation) where
  originals : selected.Matches observed
  boundary : CheckedBoundary previous.time previous.volume selected.reaction selected.reset
    previous.value observed.prepared
  reaction : CheckedReaction selected.reaction observed.prepared observed.after selected.tolerance

def CheckedSubstep.check (previous : ClockedState) (selected : SubstepSelection)
    (observed : SubstepObservation) : Except Failure (CheckedSubstep previous selected observed) :=
  if originals : selected.Matches observed then
    match CheckedBoundary.check previous.time previous.volume selected.reaction selected.reset
        previous.value observed.prepared with
    | none => .error .boundaryRejected
    | some boundary =>
      match CheckedReaction.check selected.reaction observed.prepared observed.after selected.tolerance with
      | none => .error .reactionRejected
      | some reaction => .ok ⟨originals, boundary, reaction⟩
  else .error .foreignSubstep

theorem CheckedSubstep.conserves {previous selected observed}
    (substep : CheckedSubstep previous selected observed) :
    (selected.next observed).value.total = previous.value.total :=
  substep.reaction.admitted.2.2.2.1.trans substep.boundary.realizes.2.2.1

theorem CheckedSubstep.clock_advances {previous selected observed}
    (substep : CheckedSubstep previous selected observed) :
    previous.time < (selected.next observed).time :=
  substep.boundary.admitted.1.trans_lt substep.reaction.admitted.1.1

structure Radius where
  mobile : ℚ
  product : ℚ
  concentration : ℚ
  deriving DecidableEq

def Radius.Encloses (radius : Radius) (candidate : State ℚ) (reference : State ℝ) : Prop :=
  |(candidate.mobile : ℝ) - reference.mobile| ≤ (radius.mobile : ℝ) ∧
  |(candidate.product : ℝ) - reference.product| ≤ (radius.product : ℝ) ∧
  |(candidate.concentration : ℝ) - reference.concentration| ≤ (radius.concentration : ℝ)

def Radius.advance (radius : Radius) (selected : SubstepSelection) : Radius :=
  ⟨radius.mobile + selected.tolerance, 2 * radius.mobile + radius.product + selected.tolerance,
    (radius.mobile + selected.tolerance) / selected.reaction.volume⟩

theorem CheckedSubstep.encloses {previous selected observed}
    (substep : CheckedSubstep previous selected observed) {prior reference : State ℝ}
    {incoming : Radius} (error : incoming.Encloses previous.value prior)
    (equations : selected.reaction.Equations prior.mobile prior.product reference) :
    (incoming.advance selected).Encloses (selected.next observed).value reference := by
  obtain ⟨mobile, product, _, _⟩ := substep.boundary.realizes
  have result := substep.reaction.errors equations (incomingMobile := incoming.mobile)
    (incomingProduct := incoming.product)
    (by simpa only [mobile] using error.1) (by simpa only [product] using error.2.1)
  simpa only [Radius.Encloses, Radius.advance, SubstepSelection.next, Rat.cast_add, Rat.cast_mul,
    Rat.cast_ofNat, Rat.cast_div] using result

#print axioms Reaction.balance_is_physical
#print axioms Reaction.mass_error_le_balance_error
#print axioms Reaction.residual_bounds_mobile
#print axioms Reaction.Equations.mobile_le_before
#print axioms Reaction.exists_unique
#print axioms CheckedReaction.accepts_exact
#print axioms CheckedReaction.errors
#print axioms CheckedBoundary.accepts_exact
#print axioms CheckedBoundary.realizes
#print axioms CheckedSubstep.conserves
#print axioms CheckedSubstep.clock_advances
#print axioms CheckedSubstep.encloses

end GeoLean.Dynamics.QuadraticReactiveTransport
