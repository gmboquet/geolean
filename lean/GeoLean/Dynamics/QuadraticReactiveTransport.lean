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
  | sequenceMismatch
  | unapprovedHorizon
  | terminalClockMismatch
  | initialAfterTransportMismatch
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

inductive CheckedChain : ClockedState → List SubstepSelection → List SubstepObservation → ClockedState → Type
  | nil (current : ClockedState) : CheckedChain current [] [] current
  | cons {current terminal : ClockedState} {selected : SubstepSelection} {observed : SubstepObservation}
      {schedule : List SubstepSelection} {observations : List SubstepObservation}
      (head : CheckedSubstep current selected observed)
      (tail : CheckedChain (selected.next observed) schedule observations terminal) :
      CheckedChain current (selected :: schedule) (observed :: observations) terminal

def checkChain (current : ClockedState) :
    (schedule : List SubstepSelection) → (observations : List SubstepObservation) →
      Except Failure (Σ terminal, CheckedChain current schedule observations terminal)
  | [], [] => .ok ⟨current, .nil current⟩
  | selected :: remaining, observed :: observations => do
      let first ← CheckedSubstep.check current selected observed
      let ⟨terminal, checked⟩ ← checkChain (selected.next observed) remaining observations
      return ⟨terminal, .cons first checked⟩
  | [], _ :: _ | _ :: _, [] => .error .sequenceMismatch

theorem CheckedChain.conserves {initial schedule observations terminal}
    (chain : CheckedChain initial schedule observations terminal) :
    terminal.value.total = initial.value.total := by
  induction chain with
  | nil => rfl
  | cons head _ tail => exact tail.trans head.conserves

theorem CheckedChain.clock_ordered {initial schedule observations terminal}
    (chain : CheckedChain initial schedule observations terminal) :
    initial.time ≤ terminal.time := by
  induction chain with
  | nil => exact le_rfl
  | cons head _ tail => exact head.clock_advances.le.trans tail

inductive RealReactionPath : State ℝ → List SubstepSelection → State ℝ → Prop
  | nil (state : State ℝ) : RealReactionPath state [] state
  | cons {start next terminal : State ℝ} {selected : SubstepSelection} {rest : List SubstepSelection}
      (step : selected.reaction.Equations start.mobile start.product next)
      (tail : RealReactionPath next rest terminal) :
      RealReactionPath start (selected :: rest) terminal

/-- The true constrained real trajectory exists for the entire checked
schedule. Its actual endpoint conserves total mass and satisfies the
computably accumulated three-variable error bound. -/
theorem CheckedChain.real_reference {initial schedule observations terminal}
    (chain : CheckedChain initial schedule observations terminal)
    {initialReal : State ℝ} (mobile_nonnegative : 0 ≤ initialReal.mobile)
    (product_nonnegative : 0 ≤ initialReal.product) {incoming : Radius}
    (initial_error : incoming.Encloses initial.value initialReal) :
    ∃ reference, RealReactionPath initialReal schedule reference ∧
      reference.total = initialReal.total ∧
      (schedule.foldl Radius.advance incoming).Encloses terminal.value reference := by
  induction chain generalizing initialReal incoming with
  | nil => exact ⟨initialReal, .nil _, rfl, initial_error⟩
  | cons head _ later =>
    obtain ⟨next, law, _⟩ :=
      Reaction.exists_unique head.reaction.admitted.1 mobile_nonnegative product_nonnegative
    have nextError := head.encloses initial_error law
    obtain ⟨reference, equations, conserved, bound⟩ :=
      later law.mobile_nonnegative law.product_nonnegative nextError
    exact ⟨reference, .cons law equations, conserved.trans law.mass_balance, bound⟩

structure CheckedHistory (initial : ClockedState) (finish : ℚ) (maximumSubsteps : Nat)
    (schedule : List SubstepSelection) (observations : List SubstepObservation) where
  terminal : ClockedState
  admitted_horizon : 0 < schedule.length ∧ schedule.length ≤ maximumSubsteps
  steps : CheckedChain initial schedule observations terminal
  finish_exact : terminal.time = finish

def CheckedHistory.check (initial : ClockedState) (finish : ℚ) (maximumSubsteps : Nat)
    (schedule : List SubstepSelection) (observations : List SubstepObservation) :
    Except Failure (CheckedHistory initial finish maximumSubsteps schedule observations) :=
  if horizon : 0 < schedule.length ∧ schedule.length ≤ maximumSubsteps then
    match checkChain initial schedule observations with
    | .error reason => .error reason
    | .ok ⟨terminal, steps⟩ =>
      if exact : terminal.time = finish then .ok ⟨terminal, horizon, steps, exact⟩
      else .error .terminalClockMismatch
  else .error .unapprovedHorizon

open GeoLean.FEM

structure CellSelection where
  original : SourceIndex
  initialVolume : ℚ
  storedProduct : ℚ
  maximumSubsteps : Nat
  schedule : List SubstepSelection

structure CellObservations where
  original : SourceIndex
  postTransport : State ℚ
  stages : List SubstepObservation

/-- The reaction consumes the transported cell mass, obtained from the exact
cell average and width. The previous product stock is carried unchanged. -/
def CellSelection.initial (selected : CellSelection) (transport : FiniteVolumeTransport.Selection)
    (cell : Fin transport.initial.length) : ClockedState :=
  let mobile := transport.parameters.width * transport.next cell
  ⟨transport.parameters.start, selected.initialVolume,
    ⟨mobile, selected.storedProduct, mobile / selected.initialVolume⟩⟩

structure CheckedCell (transport : FiniteVolumeTransport.Selection) (cell : Fin transport.initial.length)
    (selected : CellSelection) (original : CellObservations) where
  linked : original.original = selected.original ∧
    original.postTransport = (selected.initial transport cell).value ∧ 0 ≤ selected.storedProduct
  history : CheckedHistory (selected.initial transport cell) transport.parameters.finish
    selected.maximumSubsteps selected.schedule original.stages

def CheckedCell.check (transport : FiniteVolumeTransport.Selection) (cell : Fin transport.initial.length)
    (selected : CellSelection) (original : CellObservations) :
    Except Failure (CheckedCell transport cell selected original) :=
  if linked : original.original = selected.original ∧
      original.postTransport = (selected.initial transport cell).value ∧ 0 ≤ selected.storedProduct then
    (CheckedHistory.check (selected.initial transport cell) transport.parameters.finish
      selected.maximumSubsteps selected.schedule original.stages).map (CheckedCell.mk linked)
  else .error .initialAfterTransportMismatch

theorem CheckedCell.mass_balance {transport cell selected original}
    (checked : CheckedCell transport cell selected original) :
    checked.history.terminal.value.total =
      transport.parameters.width * transport.next cell + selected.storedProduct :=
  checked.history.steps.conserves

def State.real (state : State ℚ) : State ℝ :=
  ⟨(state.mobile : ℝ), (state.product : ℝ), (state.concentration : ℝ)⟩

def Radius.zero : Radius := ⟨0, 0, 0⟩

/-- The exact real local reference starts from the checked transport result
with zero input error for this split-discretization scope. -/
theorem CheckedCell.real_reference {transport submitted cell selected original}
    (checked : CheckedCell transport cell selected original)
    (grid : FiniteVolumeTransport.CheckedStep transport submitted) :
    ∃ reference, RealReactionPath (selected.initial transport cell).value.real selected.schedule reference ∧
      reference.total = (selected.initial transport cell).value.real.total ∧
      (selected.schedule.foldl Radius.advance Radius.zero).Encloses
        checked.history.terminal.value reference := by
  have mobile : 0 ≤ (selected.initial transport cell).value.mobile :=
    mul_nonneg grid.valid.1.1.le (grid.nonnegative_output cell)
  have product : 0 ≤ (selected.initial transport cell).value.product := checked.linked.2.2
  have realMobile : 0 ≤ (selected.initial transport cell).value.real.mobile := by
    change 0 ≤ ((selected.initial transport cell).value.mobile : ℝ)
    exact_mod_cast mobile
  have realProduct : 0 ≤ (selected.initial transport cell).value.real.product := by
    change 0 ≤ ((selected.initial transport cell).value.product : ℝ)
    exact_mod_cast product
  exact checked.history.steps.real_reference realMobile realProduct
    (by simp [Radius.Encloses, Radius.zero, State.real])

open scoped BigOperators

structure SplitSelection where
  transport : FiniteVolumeTransport.Selection
  maximumCells : Nat
  cells : Fin transport.initial.length → CellSelection

structure SplitOriginal (selected : SplitSelection) where
  transport : FiniteVolumeTransport.Selection
  transportReport : FiniteVolumeTransport.Report
  cells : Fin selected.transport.initial.length → CellObservations
  terminal : Fin selected.transport.initial.length → State ℚ

inductive SplitFailure where
  | cellLimit
  | transportRejected
  | transportReportMismatch
  | cellRejected (index : Nat) (reason : Failure)
  | terminalMismatch (index : Nat)
  deriving DecidableEq, Repr

structure CheckedCellReport (transport : FiniteVolumeTransport.Selection)
    (cell : Fin transport.initial.length) (selected : CellSelection) (original : CellObservations)
    (reported : State ℚ) where
  reaction : CheckedCell transport cell selected original
  reported_exact : reported = reaction.history.terminal.value

private def collectCells :
    (n : Nat) → {Result : Fin n → Type} →
    ((cell : Fin n) → Except SplitFailure (Result cell)) →
      Except SplitFailure ((cell : Fin n) → Result cell)
  | 0, _, _ => .ok (fun cell => Fin.elim0 cell)
  | n + 1, _, compute => do
    let first ← compute 0
    let rest ← collectCells n (fun cell => compute cell.succ)
    return Fin.cases first rest

structure CheckedSplit (selected : SplitSelection) (original : SplitOriginal selected) where
  cell_budget : selected.transport.initial.length ≤ selected.maximumCells
  transport : FiniteVolumeTransport.CheckedStep selected.transport original.transport
  transport_fields : original.transportReport = transport.report
  cells : ∀ cell, CheckedCellReport selected.transport cell (selected.cells cell)
    (original.cells cell) (original.terminal cell)

/-- Perform one registered Lie-split spatial and local reaction step. Every
cell keeps its own original schedule, reset observations and terminal field. -/
def CheckedSplit.check (selected : SplitSelection) (original : SplitOriginal selected) :
    Except SplitFailure (CheckedSplit selected original) :=
  if within : selected.transport.initial.length ≤ selected.maximumCells then
    match FiniteVolumeTransport.CheckedStep.check selected.transport original.transport with
    | none => .error .transportRejected
    | some grid =>
      if exactTransport : original.transportReport = grid.report then do
        let cells ← collectCells selected.transport.initial.length fun cell => do
          let reaction ← (CheckedCell.check selected.transport cell
            (selected.cells cell) (original.cells cell)).mapError (.cellRejected cell.val)
          if serves : original.terminal cell = reaction.history.terminal.value then
            return ⟨reaction, serves⟩
          else .error (.terminalMismatch cell.val)
        return ⟨within, grid, exactTransport, cells⟩
      else .error .transportReportMismatch
  else .error .cellLimit

theorem CheckedSplit.grid_mass_conserved {selected original} (certificate : CheckedSplit selected original) :
    (∑ cell, (original.terminal cell).total) =
      ∑ cell : Fin selected.transport.initial.length,
        (selected.transport.parameters.width * selected.transport.value cell +
          (selected.cells cell).storedProduct) := by
  calc
    _ = ∑ cell : Fin selected.transport.initial.length,
        (selected.transport.parameters.width * selected.transport.next cell +
          (selected.cells cell).storedProduct) := by
      apply Finset.sum_congr rfl
      intro cell _
      rw [(certificate.cells cell).reported_exact]
      exact (certificate.cells cell).reaction.mass_balance
    _ = _ := by
      simp only [Finset.sum_add_distrib, FiniteVolumeTransport.Selection.next]
      rw [selected.transport.parameters.mass_conserved selected.transport.periodic selected.transport.value]

theorem CheckedSplit.real_outputs {selected original} (certificate : CheckedSplit selected original)
    (cell : Fin selected.transport.initial.length) :
    let selectedCell := selected.cells cell
    let initial := (selectedCell.initial selected.transport cell).value.real
    ∃ reference, RealReactionPath initial selectedCell.schedule reference ∧ reference.total = initial.total ∧
      (selectedCell.schedule.foldl Radius.advance Radius.zero).Encloses (original.terminal cell) reference := by
  have checked := certificate.cells cell
  rw [checked.reported_exact]
  exact checked.reaction.real_reference certificate.transport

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
#print axioms CheckedChain.conserves
#print axioms CheckedChain.clock_ordered
#print axioms CheckedChain.real_reference
#print axioms CheckedCell.mass_balance
#print axioms CheckedCell.real_reference
#print axioms CheckedSplit.grid_mass_conserved
#print axioms CheckedSplit.real_outputs

end GeoLean.Dynamics.QuadraticReactiveTransport
