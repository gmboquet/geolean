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

def reducedResidual (reaction : Reaction) (beforeMobile originalSpread candidate : ℚ) : ℚ :=
  |candidate + reaction.coefficient / 2 * candidate ^ 2 +
    closureRadius reaction originalSpread - beforeMobile|

def mobileRadius (reaction : Reaction) (beforeMobile originalSpread candidate : ℚ) : ℚ :=
  reducedResidual reaction beforeMobile originalSpread candidate + closureRadius reaction originalSpread

def meanRadius (reaction : Reaction) (beforeMobile originalSpread candidate : ℚ) : ℚ :=
  mobileRadius reaction beforeMobile originalSpread candidate / (2 * reaction.volume)

private theorem reduced_balance_coercive {reaction : Reaction} (valid : reaction.Valid)
    {first second : ℝ} (nonnegativeFirst : 0 ≤ first) (nonnegativeSecond : 0 ≤ second) :
    |first - second| ≤ |reducedBalance reaction first - reducedBalance reaction second| := by
  have coefficient : 0 ≤ (reaction.coefficient : ℝ) / 2 := by
    apply div_nonneg _ (by norm_num)
    exact_mod_cast reaction.coefficient_nonnegative valid
  have factor : 1 ≤ 1 + (reaction.coefficient : ℝ) / 2 * (first + second) :=
    le_add_of_nonneg_right (mul_nonneg coefficient (add_nonneg nonnegativeFirst nonnegativeSecond))
  rw [show reducedBalance reaction first - reducedBalance reaction second =
      (first - second) * (1 + (reaction.coefficient : ℝ) / 2 * (first + second))
      by unfold reducedBalance; ring, abs_mul, abs_of_nonneg (zero_le_one.trans factor)]
  exact le_mul_of_one_le_right (abs_nonneg _) factor

theorem resolved_mobile_error {reaction : Reaction} {previous after : Pair ℝ}
    (valid : reaction.Valid) (resolved : Pair.Equations reaction previous after)
    {beforeMobile originalSpread candidate : ℚ}
    (prior_total : previous.mobile = (beforeMobile : ℝ))
    (prior_spread : |previous.spread| ≤ (originalSpread : ℝ)) (nonnegative : 0 ≤ candidate) :
    |(candidate : ℝ) - after.mobile| ≤ (mobileRadius reaction beforeMobile originalSpread candidate : ℝ) := by
  have nonnegativeResolved : 0 ≤ after.mobile :=
    add_nonneg resolved.left.mobile_nonnegative resolved.right.mobile_nonnegative
  apply (reduced_balance_coercive valid (by exact_mod_cast nonnegative) nonnegativeResolved).trans
  have sum := resolved.mobile_balance
  rw [prior_total] at sum
  rw [show reducedBalance reaction (candidate : ℝ) - reducedBalance reaction after.mobile =
    (reducedBalance reaction (candidate : ℝ) + (closureRadius reaction originalSpread : ℝ) -
      (beforeMobile : ℝ)) + (after.closure reaction - (closureRadius reaction originalSpread : ℝ))
    by linarith only [sum]]
  apply (abs_add_le _ _).trans
  rw [mobileRadius, Rat.cast_add]
  apply add_le_add _ (resolved.closure_enclosed valid prior_spread)
  unfold reducedResidual reducedBalance
  push_cast
  exact le_rfl

/-- Exact aggregate conservation and the common reconstruction retain the
closure error in both the product stock and the concentration observable. -/
theorem resolved_output_errors {reaction : Reaction} {previous after : Pair ℝ}
    (valid : reaction.Valid) (resolved : Pair.Equations reaction previous after)
    {beforeMobile beforeProduct originalSpread : ℚ} {candidate : State ℚ}
    (prior_mobile : previous.mobile = (beforeMobile : ℝ))
    (prior_product : previous.product = (beforeProduct : ℝ))
    (prior_spread : |previous.spread| ≤ (originalSpread : ℝ)) (nonnegative : 0 ≤ candidate.mobile)
    (conserved : candidate.total = beforeMobile + beforeProduct)
    (reconstruction : candidate.concentration = candidate.mobile / (2 * reaction.volume)) :
    |(candidate.mobile : ℝ) - after.mobile| ≤
        (mobileRadius reaction beforeMobile originalSpread candidate.mobile : ℝ) ∧
    |(candidate.product : ℝ) - after.product| ≤
        (mobileRadius reaction beforeMobile originalSpread candidate.mobile : ℝ) ∧
    |(candidate.concentration : ℝ) - after.averageConcentration| ≤
        (meanRadius reaction beforeMobile originalSpread candidate.mobile : ℝ) := by
  have mobile := resolved_mobile_error valid resolved prior_mobile prior_spread nonnegative
  have real_conserved : (candidate.mobile : ℝ) + (candidate.product : ℝ) =
      (beforeMobile : ℝ) + (beforeProduct : ℝ) := by
    exact_mod_cast (show candidate.mobile + candidate.product = beforeMobile + beforeProduct from conserved)
  have balance := resolved.mass_conserved
  rw [prior_mobile, prior_product] at balance
  have product : (candidate.product : ℝ) - after.product = -((candidate.mobile : ℝ) - after.mobile) := by
    linarith only [real_conserved, balance]
  have actual_reconstruction : (candidate.concentration : ℝ) =
      (candidate.mobile : ℝ) / (2 * (reaction.volume : ℝ)) := by exact_mod_cast reconstruction
  refine ⟨mobile, ?_, ?_⟩
  · rwa [product, abs_neg]
  · have volume : 0 < (reaction.volume : ℝ) := by exact_mod_cast valid.2.1
    rw [actual_reconstruction, resolved.average_reconstructed valid, ← sub_div, abs_div,
      abs_of_pos (by positivity : 0 < 2 * (reaction.volume : ℝ))]
    simpa only [meanRadius, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat] using
      div_le_div_of_nonneg_right mobile (by positivity : 0 ≤ 2 * (reaction.volume : ℝ))

open GeoLean.General (SourceIndex)

structure Inputs where
  model : SourceIndex
  priorState : SourceIndex
  priorSpread : SourceIndex
  reaction : Reaction
  mobile : ℚ
  product : ℚ
  spreadUpper : ℚ
  deriving DecidableEq

structure Domain where
  maximumDuration : ℚ
  maximumCoefficient : ℚ
  maximumPriorMobile : ℚ
  maximumPriorSpread : ℚ

def Inputs.Within (inputs : Inputs) (domain : Domain) : Prop :=
  inputs.reaction.Valid ∧ inputs.reaction.finish - inputs.reaction.start ≤ domain.maximumDuration ∧
    inputs.reaction.coefficient ≤ domain.maximumCoefficient ∧
    0 ≤ inputs.mobile ∧ inputs.mobile ≤ domain.maximumPriorMobile ∧ 0 ≤ inputs.product ∧
    0 ≤ inputs.spreadUpper ∧ inputs.spreadUpper ≤ domain.maximumPriorSpread

instance (inputs : Inputs) (domain : Domain) : Decidable (inputs.Within domain) := by
  unfold Inputs.Within
  infer_instance

structure Selection where
  originals : Inputs
  domain : Domain
  maximumMeanError : ℚ

structure OutputErrors where
  closureCenter : ℚ
  closureRadius : ℚ
  solverResidual : ℚ
  massRadius : ℚ
  concentrationRadius : ℚ
  deriving DecidableEq

def Inputs.outputErrors (inputs : Inputs) (afterMobile : ℚ) : OutputErrors :=
  let center := closureRadius inputs.reaction inputs.spreadUpper
  ⟨center, center,
    reducedResidual inputs.reaction inputs.mobile inputs.spreadUpper afterMobile,
    mobileRadius inputs.reaction inputs.mobile inputs.spreadUpper afterMobile,
    meanRadius inputs.reaction inputs.mobile inputs.spreadUpper afterMobile⟩

structure Report where
  state : State ℚ
  errors : OutputErrors
  deriving DecidableEq

def Report.Valid (report : Report) (inputs : Inputs) : Prop :=
  (0 ≤ report.state.mobile ∧ 0 ≤ report.state.product ∧ report.state.mobile ≤ inputs.mobile ∧
    report.state.total = inputs.mobile + inputs.product ∧
    report.state.concentration = report.state.mobile / (2 * inputs.reaction.volume)) ∧
  report.errors = inputs.outputErrors report.state.mobile

instance (report : Report) (inputs : Inputs) : Decidable (report.Valid inputs) := by
  unfold Report.Valid
  infer_instance

inductive Failure where
  | originalMismatch
  | outsideDeclaredDomain
  | reportMismatch
  | requestedAccuracyExceeded
  deriving DecidableEq, Repr

structure CheckedReduction (selected : Selection) (submitted : Inputs) (report : Report) : Type where
  originals : submitted = selected.originals
  within : submitted.Within selected.domain
  report_valid : report.Valid submitted
  useful : report.errors.concentrationRadius ≤ selected.maximumMeanError

def CheckedReduction.check (selected : Selection) (submitted : Inputs) (report : Report) :
    Except Failure (CheckedReduction selected submitted report) :=
  if originals : submitted = selected.originals then
    if within : submitted.Within selected.domain then
      if valid : report.Valid submitted then
        if useful : report.errors.concentrationRadius ≤ selected.maximumMeanError then
          .ok ⟨originals, within, valid, useful⟩
        else .error .requestedAccuracyExceeded
      else .error .reportMismatch
    else .error .outsideDeclaredDomain
  else .error .originalMismatch

theorem CheckedReduction.retains_all_bounds {selected submitted report}
    (proof : CheckedReduction selected submitted report) :
    report.errors = selected.originals.outputErrors report.state.mobile ∧
      report.errors.concentrationRadius ≤ selected.maximumMeanError := by
  rw [← proof.originals]
  exact ⟨proof.report_valid.2, proof.useful⟩

structure Inputs.Compatible (inputs : Inputs) (previous : Pair ℝ) : Prop where
  left_mobile : 0 ≤ previous.left.mobile
  left_product : 0 ≤ previous.left.product
  right_mobile : 0 ≤ previous.right.mobile
  right_product : 0 ≤ previous.right.product
  mobile : previous.mobile = (inputs.mobile : ℝ)
  product : previous.product = (inputs.product : ℝ)
  spread : |previous.spread| ≤ (inputs.spreadUpper : ℝ)

structure Enclosure (report : Report) (after : Pair ℝ) : Prop where
  same_total : after.mobile + after.product = (report.state.total : ℝ)
  mobile : |(report.state.mobile : ℝ) - after.mobile| ≤ (report.errors.massRadius : ℝ)
  product : |(report.state.product : ℝ) - after.product| ≤ (report.errors.massRadius : ℝ)
  mean : |(report.state.concentration : ℝ) - after.averageConcentration| ≤
    (report.errors.concentrationRadius : ℝ)

theorem CheckedReduction.encloses {selected submitted report}
    (proof : CheckedReduction selected submitted report) {previous after : Pair ℝ}
    (selectedPrior : selected.originals.Compatible previous)
    (selectedModel : Pair.Equations selected.originals.reaction previous after) :
    Enclosure report after ∧
      |(report.state.concentration : ℝ) - after.averageConcentration| ≤ (selected.maximumMeanError : ℝ) := by
  have prior : submitted.Compatible previous := by simpa only [proof.originals] using selectedPrior
  have model : Pair.Equations submitted.reaction previous after := by
    simpa only [proof.originals] using selectedModel
  obtain ⟨⟨nonnegative, _, _, total, reconstruct⟩, exactErrors⟩ := proof.report_valid
  obtain ⟨mobile, product, mean⟩ := resolved_output_errors proof.within.1 model
    prior.mobile prior.product prior.spread nonnegative total reconstruct
  have conserved : after.mobile + after.product = (report.state.total : ℝ) := by
    rw [model.mass_conserved, prior.mobile, prior.product, total, Rat.cast_add]
  have enclosure : Enclosure report after := by
    constructor
    · exact conserved
    · simpa only [exactErrors, Inputs.outputErrors] using mobile
    · simpa only [exactErrors, Inputs.outputErrors] using product
    · simpa only [exactErrors, Inputs.outputErrors] using mean
  exact ⟨enclosure, enclosure.mean.trans (by exact_mod_cast proof.useful)⟩

/-- Every compatible complete prior has a resolved real update, and every
exact update is enclosed by the checked reduced concentration. -/
theorem CheckedReduction.real_reference {selected submitted report}
    (proof : CheckedReduction selected submitted report) {previous : Pair ℝ}
    (prior : selected.originals.Compatible previous) :
    ∃ after, Pair.Equations selected.originals.reaction previous after ∧ Enclosure report after ∧
      |(report.state.concentration : ℝ) - after.averageConcentration| ≤ (selected.maximumMeanError : ℝ) := by
  have valid : selected.originals.reaction.Valid := by simpa only [proof.originals] using proof.within.1
  obtain ⟨left, leftLaw, _⟩ := Reaction.exists_unique valid prior.left_mobile prior.left_product
  obtain ⟨right, rightLaw, _⟩ := Reaction.exists_unique valid prior.right_mobile prior.right_product
  have exactPair : Pair.Equations selected.originals.reaction previous ⟨left, right⟩ :=
    ⟨leftLaw, rightLaw⟩
  exact ⟨⟨left, right⟩, exactPair, proof.encloses prior exactPair⟩

#print axioms Pair.Equations.mobile_balance
#print axioms Pair.Equations.mass_conserved
#print axioms Pair.Equations.spread_memory
#print axioms Pair.Equations.spread_contracts
#print axioms Pair.Equations.closure_enclosed
#print axioms Pair.Equations.average_reconstructed
#print axioms resolved_mobile_error
#print axioms resolved_output_errors
#print axioms CheckedReduction.retains_all_bounds
#print axioms CheckedReduction.encloses
#print axioms CheckedReduction.real_reference

end GeoLean.Dynamics.QuadraticReactionCoarseGraining
