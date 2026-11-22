import GeoLean.General.SolverIEEESource

/-! Replay a solver packet and separate request from their original bytes.
Both arithmetic profiles use the same original discrete problem, stability
check, and computed transformed-residual bound. -/
namespace GeoLean.General.SolverReplay

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.General.LinearSystem GeoLean.General.SolverSource

private theorem fold_max_le {xs : List ℚ} {upper : ℚ} (nonnegative : 0 ≤ upper)
    (bounded : ∀ x ∈ xs, x ≤ upper) : xs.foldr max 0 ≤ upper := by
  induction xs with
  | nil => exact nonnegative
  | cons head tail ih =>
    exact max_le (bounded head (by simp)) (ih fun x member => bounded x (by simp [member]))

private theorem le_fold_max {xs : List ℚ} {x : ℚ} (member : x ∈ 0 :: xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil =>
    simp only [List.mem_singleton] at member
    subst x
    exact le_rfl
  | cons head tail ih =>
    rcases List.mem_cons.mp member with rfl | member
    · exact (ih (by simp)).trans (le_max_right _ _)
    · rcases List.mem_cons.mp member with rfl | member
      · exact le_max_left _ _
      · exact (ih (List.mem_cons_of_mem _ member)).trans (le_max_right _ _)

def transformedResidual (a : Approximation) (inverse : CSR) (i : Index a) : ℚ :=
  |applyQ (inverseA a inverse) (residual a) i|

def transformedPeak (a : Approximation) (inverse : CSR) : ℚ :=
  (List.ofFn (transformedResidual a inverse)).foldr max 0

theorem transformedPeak_is_least (a : Approximation) (inverse : CSR) (upper : ℚ) :
    transformedPeak a inverse ≤ upper ↔ 0 ≤ upper ∧ ∀ i, transformedResidual a inverse i ≤ upper := by
  constructor
  · intro bounded
    refine ⟨(le_fold_max (by simp)).trans bounded, fun i => ?_⟩
    exact (le_fold_max (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩))).trans bounded
  · rintro ⟨nonnegative, bounded⟩
    apply fold_max_le nonnegative
    intro value member
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp member
    exact bounded i

def computedEta (p : Packet) : ℚ :=
  match p.stability with
  | .dominance _ => 0
  | .approximate inverse _ => transformedPeak p.approximation inverse

/-- The bound obtained from the selected stability witness. The dominance
branch uses the checked Euclidean enclosure; the inverse branch computes
the exact maximum of the transformed original residual. -/
def coordinateRadius (p : Packet) : ℚ :=
  match p.stability with
  | .dominance lower => p.residualUpper / lower
  | .approximate _ contraction => computedEta p / (1 - contraction)

theorem computed_eta_preserves_validity {p eta radius} (valid : Valid p eta radius) :
    Valid p (computedEta p) radius := by
  obtain ⟨shape, nonnegative, residualPositive, residualBound, stability⟩ := valid
  refine ⟨shape, nonnegative, residualPositive, residualBound, ?_⟩
  cases kind : p.stability with
  | dominance lower => simpa only [kind] using stability
  | approximate inverse contraction =>
    rw [kind] at stability
    obtain ⟨inverseShape, dimension, contractionNonnegative, contractive, etaNonnegative, rows, upper, bound⟩ := stability
    let peak := transformedPeak p.approximation inverse
    have exactPeak := (transformedPeak_is_least p.approximation inverse peak).mp le_rfl
    have peak_le_eta : peak ≤ eta :=
      (transformedPeak_is_least p.approximation inverse eta).mpr ⟨etaNonnegative, upper⟩
    simpa only [kind, computedEta] using
      (show inverse.Valid ∧ inverse.n = p.approximation.operator.n ∧ 0 ≤ contraction ∧ contraction < 1 ∧
          0 ≤ peak ∧ (∀ i, ∑ j, |defectQ (inverseA p.approximation inverse) p.approximation.A i j| ≤ contraction) ∧
          (∀ i, transformedResidual p.approximation inverse i ≤ peak) ∧ peak / (1 - contraction) ≤ radius from
        ⟨inverseShape, dimension, contractionNonnegative, contractive, exactPeak.1, rows, exactPeak.2,
          (div_le_div_of_nonneg_right peak_le_eta (sub_nonneg.mpr contractive.le)).trans bound⟩)

theorem radius_within_request {p radius} (valid : Valid p (computedEta p) radius) :
    coordinateRadius p ≤ radius := by
  have witness := valid.2.2.2.2
  cases kind : p.stability with
  | dominance lower =>
    rw [kind] at witness
    simpa [coordinateRadius, kind] using witness.2.2.2
  | approximate inverse contraction =>
    rw [kind] at witness
    simpa [coordinateRadius, kind] using witness.2.2.2.2.2.2.2

theorem computed_radius_valid {p radius} (valid : Valid p (computedEta p) radius) :
    Valid p (computedEta p) (coordinateRadius p) := by
  obtain ⟨shape, _, residualNonnegative, residualBound, witness⟩ := valid
  cases kind : p.stability with
  | dominance lower =>
    rw [kind] at witness
    obtain ⟨positive, symmetric, dominant, _⟩ := witness
    refine ⟨shape, ?_, residualNonnegative, residualBound, ?_⟩
    · simpa [coordinateRadius, kind] using div_nonneg residualNonnegative positive.le
    · simpa [coordinateRadius, kind] using
        (show 0 < lower ∧ (∀ i j, p.approximation.A i j = p.approximation.A j i) ∧
          (∀ i, lower + ∑ j, |offQ p.approximation.A i j| ≤ p.approximation.A i i) from
          ⟨positive, symmetric, dominant⟩)
  | approximate inverse contraction =>
    rw [kind] at witness
    obtain ⟨inverseShape, dimension, contractionNonnegative, contractive, etaNonnegative, rows, residuals, _⟩ := witness
    refine ⟨shape, ?_, residualNonnegative, residualBound, ?_⟩
    · simpa [coordinateRadius, kind] using div_nonneg etaNonnegative (sub_nonneg.mpr contractive.le)
    · rw [kind]
      exact ⟨inverseShape, dimension, contractionNonnegative, contractive, etaNonnegative, rows, residuals, by
        simp [coordinateRadius, kind]⟩

inductive Witness where
  | rational (data : Packet)
  | ieee (data : SourcePacket)
  deriving DecidableEq

def Witness.linear : Witness → Packet
  | .rational data => data
  | .ieee data => data.linear

def Witness.arithmetic : Witness → Prop
  | .rational _ => True
  | .ieee data => ValidArithmetic data

instance (witness : Witness) : Decidable witness.arithmetic := by
  cases witness <;> simp only [Witness.arithmetic] <;> infer_instance

def decodeWitness (bits : Nat) (value : Value) : Option Witness :=
  (decodePacket bits value).map Witness.rational <|>
    (decodeIEEEPacket bits value).map Witness.ieee

inductive Refusal where
  | packet | request | differentProblem | arithmetic | numerical
  deriving Repr, DecidableEq

structure Result where
  witness : Witness
  requested : Claim
  deriving DecidableEq

def Result.eta (r : Result) : ℚ := computedEta r.witness.linear
def Result.radius (r : Result) : ℚ := coordinateRadius r.witness.linear

def replay (originalPacket originalRequest : List UInt8) (limits : Limits) (bits : Nat) : Except Refusal Result :=
  match decodeBytes (decodeClaim bits) originalRequest limits with
  | none => .error .request
  | some requested =>
    match decodeBytes (decodeWitness bits) originalPacket limits with
    | none => .error .packet
    | some witness =>
      if witness.linear.approximation ≠ requested.approximation then .error .differentProblem
      else if ¬ witness.arithmetic then .error .arithmetic
      else if ¬ Valid witness.linear (computedEta witness.linear) requested.radius then .error .numerical
      else .ok ⟨witness, requested⟩

structure Consequences (originalPacket originalRequest : List UInt8) (limits : Limits) (bits : Nat)
    (result : Result) : Prop where
  packet : ∃ source, Grammar.ByteDocument originalPacket source ∧ Grammar.Admissible limits originalPacket source ∧
    decodeWitness bits source = some result.witness
  request : ∃ goal, Grammar.ByteDocument originalRequest goal ∧ Grammar.Admissible limits originalRequest goal ∧
    decodeClaim bits goal = some result.requested
  exactProblem : result.witness.linear.approximation = result.requested.approximation
  arithmetic : result.witness.arithmetic
  witnesses : Valid result.witness.linear result.eta result.requested.radius
  radius : result.radius ≤ result.requested.radius
  derivedSolution : (Claim.mk result.requested.approximation result.radius).denotation
  solution : result.requested.denotation

theorem Consequences.ieee_outward_residual_upper
    {originalPacket originalRequest limits bits result data}
    (accepted : Consequences originalPacket originalRequest limits bits result)
    (profile : result.witness = .ieee data) :
    ∃ upper,
      IEEE.decode data.residualEnclosure.format data.residualEnclosure.upper = some upper ∧
      (∑ i, residual data.linear.approximation i ^ 2) ≤ upper.rational ^ 2 := by
  have arithmetic : ValidArithmetic data := by
    simpa only [profile, Witness.arithmetic] using accepted.arithmetic
  have numeric : Valid data.linear result.eta result.requested.radius := by
    simpa only [profile, Witness.linear] using accepted.witnesses
  exact ⟨arithmetic.checkedEnclosure.upper, arithmetic.checkedEnclosure.upperDecoded,
    arithmetic.residual_squared_le_outward_upper numeric⟩

theorem replay_sound {originalPacket originalRequest limits bits result}
    (accepted : replay originalPacket originalRequest limits bits = .ok result) :
    Consequences originalPacket originalRequest limits bits result := by
  unfold replay at accepted
  cases request : decodeBytes (decodeClaim bits) originalRequest limits with
  | none => simp [request] at accepted
  | some requested =>
    cases packet : decodeBytes (decodeWitness bits) originalPacket limits with
    | none => simp [request, packet] at accepted
    | some witness =>
      by_cases exactProblem : witness.linear.approximation = requested.approximation
      · by_cases arithmetic : witness.arithmetic
        · by_cases numeric : Valid witness.linear (computedEta witness.linear) requested.radius
          · have same : (⟨witness, requested⟩ : Result) = result := by
              simpa [request, packet, exactProblem, arithmetic, numeric] using accepted
            subst result
            have exactClaim : (⟨witness.linear.approximation, requested.radius⟩ : Claim) = requested := by
              cases requested
              simp_all
            refine ⟨decodeBytes_sound packet, decodeBytes_sound request, exactProblem, arithmetic, numeric,
              radius_within_request numeric, ?_, exactClaim ▸ claim_sound witness.linear _ _ numeric⟩
            rw [← exactProblem]
            exact claim_sound witness.linear _ _ (computed_radius_valid numeric)
          · simp [request, packet, exactProblem, arithmetic, numeric] at accepted
        · simp [request, packet, exactProblem, arithmetic] at accepted
      · simp [request, packet, exactProblem] at accepted

theorem replay_of_valid_witness {originalPacket originalRequest limits bits requested witness eta}
    (request : decodeBytes (decodeClaim bits) originalRequest limits = some requested)
    (packet : decodeBytes (decodeWitness bits) originalPacket limits = some witness)
    (exactProblem : witness.linear.approximation = requested.approximation)
    (arithmetic : witness.arithmetic) (numeric : Valid witness.linear eta requested.radius) :
    replay originalPacket originalRequest limits bits = .ok ⟨witness, requested⟩ := by
  simp [replay, request, packet, exactProblem, arithmetic, computed_eta_preserves_validity numeric]

#print axioms transformedPeak_is_least
#print axioms computed_eta_preserves_validity
#print axioms radius_within_request
#print axioms computed_radius_valid
#print axioms Consequences.ieee_outward_residual_upper
#print axioms replay_sound
#print axioms replay_of_valid_witness

end GeoLean.General.SolverReplay
