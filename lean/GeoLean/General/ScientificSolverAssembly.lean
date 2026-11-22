import GeoLean.General.ScientificTypes
import GeoLean.General.SolverReplay
import GeoLean.General.SolverCertificates

namespace GeoLean.General.ScientificSolverAssembly
open GeoLean.General.LinearSystem GeoLean.General.SolverReplay
open scoped BigOperators

/-- Independently selected originals for the assembled scientific problem. -/
structure Sources where
  model : SourceIndex
  mesh : SourceIndex
  material : SourceIndex
  load : SourceIndex
  quantity : SourceIndex
  deriving DecidableEq

structure Selection (Model : Type) where
  sources : Sources
  model : Model
  request : Claim
  deriving DecidableEq

structure Checked {Model : Type} (assemble : Model → Option Approximation)
    (selected submitted : Selection Model) (originalPacket originalRequest : List UInt8)
    (limits : GeoLean.Wire.Limits) (bits : Nat) (result : Result) : Type where
  source_exact : submitted = selected
  assembled : assemble selected.model = some selected.request.approximation
  request_exact : result.requested = selected.request
  solver : Consequences originalPacket originalRequest limits bits result

/-- Match the source selection and the checked solve to a fresh assembly of the selected model. -/
def check {Model : Type} [DecidableEq Model] (assemble : Model → Option Approximation)
    (selected submitted : Selection Model) {originalPacket originalRequest limits bits result}
    (replayed : Consequences originalPacket originalRequest limits bits result) :
    Option (Checked assemble selected submitted originalPacket originalRequest limits bits result) :=
  if exactBinding : submitted = selected ∧
      assemble selected.model = some selected.request.approximation ∧
      result.requested = selected.request then
    some ⟨exactBinding.1, exactBinding.2.1, exactBinding.2.2, replayed⟩
  else none

theorem check_accepts {Model : Type} [DecidableEq Model] (assemble : Model → Option Approximation)
    (selected submitted : Selection Model) {originalPacket originalRequest limits bits result}
    (replayed : Consequences originalPacket originalRequest limits bits result) :
    (check assemble selected submitted replayed).isSome = true ↔
      submitted = selected ∧ assemble selected.model = some selected.request.approximation ∧
        result.requested = selected.request := by
  unfold check
  split <;> simp_all

theorem Checked.scientific_request {Model : Type} {assemble : Model → Option Approximation}
    {selected submitted : Selection Model} {originalPacket originalRequest limits bits result}
    (checked : Checked assemble selected submitted originalPacket originalRequest limits bits result) :
    selected.request.denotation :=
  checked.request_exact ▸ checked.solver.solution

def affineValue {n : Nat} (quantity : Affine) (state : Fin n → ℝ) : ℝ :=
  (quantity.offset : ℝ) + ∑ i, (quantity.weights[i.val]?.getD 0 : ℚ) * state i

noncomputable def affineRadius {n : Nat} (quantity : Affine) (radius : ℚ) : ℝ :=
  (∑ i : Fin n, |((quantity.weights[i.val]?.getD 0 : ℚ) : ℝ)|) * (radius : ℝ)

/-- Use the original checked affine quantity to derive its algebraic allowance. -/
noncomputable def Checked.affineAlgebraicError
    {Model : Type} {assemble : Model → Option Approximation} {selected submitted : Selection Model}
    {originalPacket originalRequest limits bits result}
    (checked : Checked assemble selected submitted originalPacket originalRequest limits bits result)
    (state : Index selected.request.approximation → ℝ)
    (solves : solution selected.request.approximation state)
    (quantity : Affine) (recorded : selected.request.approximation.qoi = some quantity) :
    SolverErrorEvidence
      (affineValue quantity state - affineValue quantity (fun i => (selected.request.approximation.v i : ℝ))) := by
  have exact : (Claim.mk selected.request.approximation result.radius).denotation := by
    rw [← checked.request_exact]
    exact checked.solver.derivedSolution
  have enclosure := (exact.2 state solves).2
  refine .bounded (affineRadius (n := selected.request.approximation.operator.n) quantity result.radius) ?_
  simpa [qoiBound, recorded, affineValue, affineRadius] using enclosure

theorem Checked.affineAlgebraicError_radius
    {Model : Type} {assemble : Model → Option Approximation} {selected submitted : Selection Model}
    {originalPacket originalRequest limits bits result}
    (checked : Checked assemble selected submitted originalPacket originalRequest limits bits result)
    (state : Index selected.request.approximation → ℝ)
    (solves : solution selected.request.approximation state)
    (quantity : Affine) (recorded : selected.request.approximation.qoi = some quantity) :
    ((checked.affineAlgebraicError state solves quantity recorded).allowance.map Subtype.val) =
      some (affineRadius (n := selected.request.approximation.operator.n) quantity result.radius) :=
  rfl

structure AffineErrorModel {Model : Type} (selected : Selection Model) (reference : Model → ℝ)
    (state : Index selected.request.approximation → ℝ) (quantity : Affine) where
  difference : ErrorChannel → ℝ
  algebraic_exact : difference .algebraic =
    affineValue quantity state - affineValue quantity (fun i => (selected.request.approximation.v i : ℝ))
  total_exact : reference selected.model -
    affineValue quantity (fun i => (selected.request.approximation.v i : ℝ)) = ∑ channel, difference channel

theorem AffineErrorModel.total_enclosure {Model : Type} {selected : Selection Model} {reference state quantity}
    (errors : AffineErrorModel selected reference state quantity)
    (budget : CheckedSolverErrorBudget errors.difference) :
    |reference selected.model - affineValue quantity (fun i => (selected.request.approximation.v i : ℝ))| ≤
      budget.totalRadius :=
  budget.sound _ _ errors.total_exact

/-- The same checked solve supplies the algebraic channel; every other channel needs its own witness. -/
noncomputable def Checked.checkAffineErrorBudget
    {Model : Type} {assemble : Model → Option Approximation} {selected submitted : Selection Model}
    {originalPacket originalRequest limits bits result}
    (checked : Checked assemble selected submitted originalPacket originalRequest limits bits result)
    {reference state quantity} (solves : solution selected.request.approximation state)
    (recorded : selected.request.approximation.qoi = some quantity)
    (errors : AffineErrorModel selected reference state quantity)
    (other : ∀ channel, channel ≠ .algebraic → SolverErrorEvidence (errors.difference channel)) :
    Option (CheckedSolverErrorBudget errors.difference) :=
  CheckedSolverErrorBudget.check fun channel =>
    if algebraic : channel = .algebraic then
      by
        subst channel
        rw [errors.algebraic_exact]
        exact checked.affineAlgebraicError state solves quantity recorded
    else other channel algebraic

theorem Checked.checkAffineErrorBudget_refuses_unresolved
    {Model : Type} {assemble : Model → Option Approximation} {selected submitted : Selection Model}
    {originalPacket originalRequest limits bits result}
    (checked : Checked assemble selected submitted originalPacket originalRequest limits bits result)
    {reference state quantity} (solves : solution selected.request.approximation state)
    (recorded : selected.request.approximation.qoi = some quantity)
    (errors : AffineErrorModel selected reference state quantity)
    (other : ∀ channel, channel ≠ .algebraic → SolverErrorEvidence (errors.difference channel))
    (channel : ErrorChannel) (nonalgebraic : channel ≠ .algebraic)
    (missing : other channel nonalgebraic = .unresolved) :
    (checked.checkAffineErrorBudget solves recorded errors other).isSome = false := by
  unfold checkAffineErrorBudget
  apply CheckedSolverErrorBudget.refuses_unresolved _ channel
  simp [nonalgebraic, missing]

inductive Refusal where
  | solver (reason : SolverReplay.Refusal)
  | assembly
  deriving DecidableEq, Repr

/-- Recheck original solver bytes and bind their result to the independently selected assembly. -/
def replayScientific {Model : Type} [DecidableEq Model] (assemble : Model → Option Approximation)
    (selected submitted : Selection Model) (originalPacket originalRequest : List UInt8)
    (limits : GeoLean.Wire.Limits) (bits : Nat) :
    Except Refusal (Σ result, Checked assemble selected submitted originalPacket originalRequest limits bits result) :=
  match original : SolverReplay.replay originalPacket originalRequest limits bits with
  | .error reason => .error (.solver reason)
  | .ok result =>
    match check assemble selected submitted (replay_sound original) with
    | none => .error .assembly
    | some checked => .ok ⟨result, checked⟩

theorem replayScientific_checks {Model : Type} [DecidableEq Model] (assemble : Model → Option Approximation)
    (selected submitted : Selection Model) {originalPacket originalRequest limits bits result}
    (replayed : SolverReplay.replay originalPacket originalRequest limits bits = .ok result) :
    (replayScientific assemble selected submitted originalPacket originalRequest limits bits).toOption.isSome = true ↔
      submitted = selected ∧ assemble selected.model = some selected.request.approximation ∧
        result.requested = selected.request := by
  calc
    _ ↔ (check assemble selected submitted (replay_sound replayed)).isSome = true := by
      unfold replayScientific
      split
      · rename_i reason refused
        rw [replayed] at refused
        contradiction
      · rename_i actual accepted
        have same := Except.ok.inj (accepted.symm.trans replayed)
        subst actual
        cases check assemble selected submitted (replay_sound replayed) <;> rfl
    _ ↔ _ := check_accepts assemble selected submitted (replay_sound replayed)

#print axioms check_accepts
#print axioms Checked.scientific_request
#print axioms Checked.affineAlgebraicError_radius
#print axioms AffineErrorModel.total_enclosure
#print axioms Checked.checkAffineErrorBudget_refuses_unresolved
#print axioms replayScientific_checks

end GeoLean.General.ScientificSolverAssembly
