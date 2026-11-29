import GeoLean.Validation.AssemblageBinomialTail
import GeoLean.Scientific.Measures
import GeoLean.Wire.Fields
import Mathlib.Data.List.Chain

/-! Exact conditional risk on a frozen family roster.

The host selects the admitted law and projects each authorized family's full
candidate observation roster to one enclosure flag. This method checks the
finite flag roster and its tail under the stipulated common Bernoulli law. -/
namespace GeoLean.Validation.HeldoutFamilyRisk

open GeoLean.Validation.AssemblageObservation
open GeoLean.Wire

structure Law where
  fixedFamilyCount : ℕ
  maximumFailureProbability : ℚ
  typeIError : ℚ
  deriving DecidableEq

structure Family where
  sha256 : String
  candidateEnclosed : Bool
  deriving DecidableEq

structure Request where
  caseId : String
  comparisonSha256 : String
  candidateModelSha256 : String
  lawSha256 : String
  law : Law
  families : List Family
  deriving DecidableEq

def maxFamilies : ℕ := 256

def Request.Valid (request : Request) : Prop :=
  0 < request.law.fixedFamilyCount ∧ request.law.fixedFamilyCount ≤ maxFamilies ∧
  request.families.length = request.law.fixedFamilyCount ∧
  (request.families.map Family.sha256).Nodup ∧
  0 < request.law.maximumFailureProbability ∧ request.law.maximumFailureProbability < 1 ∧
  0 < request.law.typeIError ∧ request.law.typeIError < 1

instance (request : Request) : Decidable request.Valid := by
  unfold Request.Valid
  infer_instance

def orderedDigests : List String → Bool
  | first :: second :: rest => decide (first.toList < second.toList) && orderedDigests (second :: rest)
  | _ => true

private theorem orderedDigests_chain {digests : List String} (ordered : orderedDigests digests = true) :
    digests.IsChain (fun first second => first.toList < second.toList) := by
  induction digests with
  | nil => simp
  | cons first rest ih =>
    cases rest with
    | nil => simp
    | cons second rest =>
      rw [orderedDigests, Bool.and_eq_true] at ordered
      exact .cons_cons (of_decide_eq_true ordered.1) (ih ordered.2)

/-- The published roster is in digest order. Adjacent comparisons suffice for
    uniqueness and preserve the original `Request.Valid` contract. -/
theorem Request.valid_of_orderedDigests (request : Request)
    (count : 0 < request.law.fixedFamilyCount ∧ request.law.fixedFamilyCount ≤ maxFamilies ∧
      request.families.length = request.law.fixedFamilyCount)
    (law : 0 < request.law.maximumFailureProbability ∧ request.law.maximumFailureProbability < 1 ∧
      0 < request.law.typeIError ∧ request.law.typeIError < 1)
    (ordered : orderedDigests (request.families.map Family.sha256) = true) : request.Valid := by
  let before : String → String → Prop := fun first second => first.toList < second.toList
  letI : Trans before before before := by
    constructor
    intro first second third firstBefore secondBefore
    show first.toList < third.toList
    exact List.lt_trans (show first.toList < second.toList from firstBefore)
      (show second.toList < third.toList from secondBefore)
  have chain : (request.families.map Family.sha256).IsChain before := orderedDigests_chain ordered
  have pairwise := chain.pairwise
  have distinctBefore : ∀ {first second : String}, before first second → first ≠ second := by
    intro first second ordered same
    subst second
    exact (List.lt_irrefl first.toList) ordered
  have distinct : (request.families.map Family.sha256).Nodup := pairwise.imp distinctBefore
  exact ⟨count.1, count.2.1, count.2.2, distinct, law⟩

def Request.enclosedFamilies (request : Request) : List String :=
  (request.families.filter Family.candidateEnclosed).map Family.sha256

def Request.conservativeFailureFamilies (request : Request) : List String :=
  (request.families.filter fun family => !family.candidateEnclosed).map Family.sha256

def Law.boundarySuccessProbability (law : Law) : ℚ :=
  1 - law.maximumFailureProbability

def Law.boundarySuccessWeight (law : Law) : ℕ :=
  law.boundarySuccessProbability.num.toNat

def Law.boundaryFailureWeight (law : Law) : ℕ :=
  law.boundarySuccessProbability.den - law.boundarySuccessWeight

structure Projection where
  fixedFamilyCount : ℕ
  candidateSuccessCount : ℕ
  enclosedFamilies : List String
  conservativeFailureFamilies : List String
  boundaryUpperTail : ℚ
  thresholdSupported : Bool
  deriving DecidableEq

def Request.project (request : Request) : Projection :=
  let law := request.law
  let enclosed := request.enclosedFamilies
  let successes := enclosed.length
  ⟨law.fixedFamilyCount, successes, enclosed, request.conservativeFailureFamilies,
    upperTail law.fixedFamilyCount successes law.boundarySuccessWeight law.boundaryFailureWeight,
    upperTailAtMost law.fixedFamilyCount successes law.boundarySuccessWeight law.boundaryFailureWeight law.typeIError⟩

private theorem boundary_weights {request : Request} (valid : request.Valid) :
    let law := request.law
    let a := law.boundarySuccessWeight
    let b := law.boundaryFailureWeight
    0 < a + b ∧ (a : ℚ) / (a + b : ℕ) = law.boundarySuccessProbability := by
  obtain ⟨_, _, _, _, failurePositive, failureBelowOne, _, _⟩ := valid
  let q := request.law.boundarySuccessProbability
  have nonnegative : 0 ≤ q := sub_nonneg.mpr failureBelowOne.le
  have belowOne : q ≤ 1 := sub_le_self 1 failurePositive.le
  have numNonnegative : 0 ≤ q.num := Rat.num_nonneg.mpr nonnegative
  have denPositive : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have ratio : (q.num.toNat : ℚ) / (q.den : ℕ) = q := by
    have exactNumerator : (q.num.toNat : ℚ) = q.num := by
      exact_mod_cast Int.toNat_of_nonneg numNonnegative
    calc
      _ = Rat.divInt q.num q.den := by rw [Rat.divInt_eq_div, Int.cast_natCast, exactNumerator]
      _ = q := Rat.num_divInt_den q
  have within : q.num.toNat ≤ q.den := by
    have bound := (div_le_iff₀ denPositive).mp (ratio ▸ belowOne)
    rw [one_mul] at bound
    exact_mod_cast bound
  have total : q.num.toNat + (q.den - q.num.toNat) = q.den := Nat.add_sub_of_le within
  change 0 < q.num.toNat + (q.den - q.num.toNat) ∧
    (q.num.toNat : ℚ) / (q.num.toNat + (q.den - q.num.toNat) : ℕ) = q
  rw [total]
  exact ⟨q.den_pos, ratio⟩

theorem Request.threshold_exact {request : Request} (valid : request.Valid) :
    request.project.thresholdSupported = true ↔ request.project.boundaryUpperTail ≤ request.law.typeIError :=
  upperTailAtMost_exact _ _ _ _ _ (boundary_weights valid).1

private def digest? (value : Value) : Option String := do
  let .string sha256 := value | none
  guard (GeoLean.Scientific.Measures.digestSyntax sha256)
  return sha256

private def decodeFamily (value : Value) : Option Family := do
  let fields ← Fields.object? ["family_sha256", "candidate_enclosed"] value
  let family ← digest? (← Fields.field? fields "family_sha256")
  let .bool enclosed ← Fields.field? fields "candidate_enclosed" | none
  return ⟨family, enclosed⟩

def decodeRequest (value : Value) : Option Request := do
  let fields ← Fields.object? ["format", "case", "comparison_sha256", "candidate_model_sha256", "law_sha256",
    "fixed_family_count", "failure_event", "maximum_failure_probability", "type_i_error", "families"] value
  Fields.literal? "geolean-w52-heldout-family-risk-request/1" (← Fields.field? fields "format")
  Fields.literal? "any-registered-candidate-observation-not-enclosed" (← Fields.field? fields "failure_event")
  let .string caseId ← Fields.field? fields "case" | none
  guard (!caseId.toList.isEmpty)
  let comparison ← digest? (← Fields.field? fields "comparison_sha256")
  let candidate ← digest? (← Fields.field? fields "candidate_model_sha256")
  let law ← digest? (← Fields.field? fields "law_sha256")
  let count ← Fields.natural? maxFamilies (← Fields.field? fields "fixed_family_count")
  let failure ← Fields.rational? 32 (← Fields.field? fields "maximum_failure_probability")
  let alpha ← Fields.rational? 32 (← Fields.field? fields "type_i_error")
  let .array roster ← Fields.field? fields "families" | none
  guard (roster.length = count)
  let families ← roster.mapM decodeFamily
  return ⟨caseId, comparison, candidate, law, ⟨count, failure, alpha⟩, families⟩

structure Checked (bytes : List UInt8) (limits : Limits) where
  request : Request
  original : Fields.decodeBytes decodeRequest bytes limits = some request
  valid : request.Valid

def replay (bytes : List UInt8) (limits : Limits) : Option (Checked bytes limits) :=
  match decoded : Fields.decodeBytes decodeRequest bytes limits with
  | none => none
  | some request =>
    if accepted : request.Valid then some ⟨request, decoded, accepted⟩ else none

/-- A verifier can prove decoding and finite roster validity separately from computing the tail. -/
theorem replay_eq_some {bytes : List UInt8} {limits : Limits} (checked : Checked bytes limits) :
    replay bytes limits = some checked := by
  obtain ⟨request, original, valid⟩ := checked
  unfold replay
  split
  · rename_i rejected
    rw [original] at rejected
    contradiction
  · rename_i decoded accepted
    have same := Option.some.inj (accepted.symm.trans original)
    subst decoded
    simp only [dif_pos valid]

/-- The exact original determines the checked family flags. The only success
    count is the number of enclosed families. The support flag compares the
    exact rational boundary tail with the admitted type-I error. -/
theorem replay_original_projection {bytes : List UInt8} {limits : Limits} (checked : Checked bytes limits) :
    (∃ value, Grammar.ByteDocument bytes value ∧ Grammar.Admissible limits bytes value ∧
      decodeRequest value = some checked.request) ∧
    checked.request.project.fixedFamilyCount = checked.request.families.length ∧
    checked.request.project.candidateSuccessCount =
      (checked.request.families.filter Family.candidateEnclosed).length ∧
    (checked.request.project.thresholdSupported = true ↔
      checked.request.project.boundaryUpperTail ≤ checked.request.law.typeIError) := by
  exact ⟨Fields.decodeBytes_sound checked.original, checked.valid.2.2.1.symm,
    by simp [Request.project, Request.enclosedFamilies], Request.threshold_exact checked.valid⟩

/-- If the admitted threshold is supported, every rational common failure
    probability in the null has probability at most the registered type-I
    error of obtaining at least the observed count under the stipulated
    fixed-size binomial law. The law has to apply to the families separately. -/
theorem replay_original_conditional_tail_bound {bytes : List UInt8} {limits : Limits}
    (checked : Checked bytes limits)
    (supported : checked.request.project.thresholdSupported = true)
    {actualSuccess actualFailure : ℕ} (positive : 0 < actualSuccess + actualFailure)
    (inNull : checked.request.law.maximumFailureProbability ≤
      (actualFailure : ℚ) / (actualSuccess + actualFailure : ℕ)) :
    upperTail checked.request.project.fixedFamilyCount checked.request.project.candidateSuccessCount
      actualSuccess actualFailure ≤ checked.request.law.typeIError := by
  let law := checked.request.law
  have boundary := boundary_weights checked.valid
  have actualComplement : (actualSuccess : ℚ) / (actualSuccess + actualFailure : ℕ) =
      1 - (actualFailure : ℚ) / (actualSuccess + actualFailure : ℕ) := by
    apply eq_sub_of_add_eq
    rw [← add_div, ← Nat.cast_add, div_self]
    exact_mod_cast positive.ne'
  have ordered : (actualSuccess : ℚ) / (actualSuccess + actualFailure : ℕ) ≤
      (law.boundarySuccessWeight : ℚ) / (law.boundarySuccessWeight + law.boundaryFailureWeight : ℕ) := by
    rw [actualComplement, boundary.2]
    exact sub_le_sub_left inNull 1
  exact (upperTail_monotone_probability _ _ positive boundary.1 ordered).trans
    ((Request.threshold_exact checked.valid).mp supported)

#print axioms Request.threshold_exact
#print axioms replay_eq_some
#print axioms replay_original_projection
#print axioms replay_original_conditional_tail_bound
end GeoLean.Validation.HeldoutFamilyRisk
