import GeoLean.Statistics.StatisticalProgramReplay

/-! Exact claim, method, and original reference roles for frontier proofs. -/
namespace GeoLean.Statistics.FrontierClaim

open GeoLean.General (SourceIndex)
open GeoLean.Statistics.StatisticalProgramReplay (decodeSourceReference)
open GeoLean.Wire

inductive Route where
  | inference
  | diagnostic
  | derivative
  | finiteRelation
  | orderedLimit
  | staticConstraint
  | sameInitialOrbit
  | invariantAverage
  | finiteHistory
  | transition
  | temporalSchedule
  | staticSchedule
  | idealUnconditional
  | idealConditional
  | idealJoint
  | deviceObservation
  deriving DecidableEq

inductive Authority where
  | conditionalMathematics
  | idealInstrument
  | descriptive
  deriving DecidableEq

def Route.authority : Route → Authority
  | .diagnostic | .deviceObservation => .descriptive
  | .idealUnconditional | .idealConditional | .idealJoint => .idealInstrument
  | _ => .conditionalMathematics

/-- Both a candidate and a reference must address this same original target.
Their outputs may have separate wire formats and separately recorded values. -/
structure Scope where
  route : Route
  candidate : SourceIndex
  target : SourceIndex
  outputMeaning : SourceIndex
  deriving DecidableEq

structure MethodOriginals where
  method : SourceIndex
  observer : SourceIndex
  request : SourceIndex
  report : SourceIndex
  deriving DecidableEq

structure Review where
  reviewEvidence : SourceIndex
  scope : Scope
  authority : Authority
  primary : MethodOriginals
  reference : MethodOriginals
  reviewer : SourceIndex
  deriving DecidableEq

def Review.Valid (review : Review) : Prop :=
  review.authority = review.scope.route.authority ∧
    review.primary.method.digest ≠ review.reference.method.digest ∧
    review.primary.observer.digest ≠ review.reference.observer.digest ∧
    review.primary.report.digest ≠ review.reference.report.digest ∧
    review.reviewer.digest ≠ review.primary.observer.digest ∧ review.reviewer.digest ≠ review.reference.observer.digest

instance (review : Review) : Decidable review.Valid := by
  unfold Review.Valid
  infer_instance

private def route? : Value → Option Route
  | .string "inference" => some .inference
  | .string "diagnostic" => some .diagnostic
  | .string "ordinary_derivative" => some .derivative
  | .string "finite_model_relation" => some .finiteRelation
  | .string "ordered_model_limit" => some .orderedLimit
  | .string "static_constraint" => some .staticConstraint
  | .string "same_initial_orbit" => some .sameInitialOrbit
  | .string "invariant_average" => some .invariantAverage
  | .string "finite_history" => some .finiteHistory
  | .string "first_transition" => some .transition
  | .string "temporal_schedule" => some .temporalSchedule
  | .string "static_schedule" => some .staticSchedule
  | .string "ideal_instrument_unconditional" => some .idealUnconditional
  | .string "ideal_instrument_conditional" => some .idealConditional
  | .string "ideal_instrument_joint" => some .idealJoint
  | .string "device_observation" => some .deviceObservation
  | _ => none

private def authority? : Value → Option Authority
  | .string "conditional_mathematics" => some .conditionalMathematics
  | .string "ideal_instrument" => some .idealInstrument
  | .string "descriptive" => some .descriptive
  | _ => none

private def original? (fields : List (String × Value)) (name : String) : Option SourceIndex := do
  decodeSourceReference (← Fields.field? fields name)

private def scope? (value : Value) : Option Scope := do
  let fields ← Fields.object? ["route", "candidate", "target", "output_meaning"] value
  return ⟨← route? (← Fields.field? fields "route"), ← original? fields "candidate", ← original? fields "target",
    ← original? fields "output_meaning"⟩

private def methodOriginals? (value : Value) : Option MethodOriginals := do
  let fields ← Fields.object? ["method", "observer", "request", "report"] value
  return ⟨← original? fields "method", ← original? fields "observer", ← original? fields "request",
    ← original? fields "report"⟩

def decodeReview (value : Value) : Option Review := do
  let fields ← Fields.object? ["format", "review_evidence", "scope", "authority", "primary", "reference", "reviewer"] value
  Fields.literal? "geolean-frontier-claim-review/1" (← Fields.field? fields "format")
  return ⟨← original? fields "review_evidence", ← scope? (← Fields.field? fields "scope"),
    ← authority? (← Fields.field? fields "authority"),
    ← methodOriginals? (← Fields.field? fields "primary"), ← methodOriginals? (← Fields.field? fields "reference"),
    ← original? fields "reviewer"⟩

inductive Failure where
  | originalRejected
  | invalidAuthorityOrReview
  | primaryScopeMismatch
  | referenceScopeMismatch
  | primaryOriginalMismatch
  | referenceOriginalMismatch
  deriving DecidableEq, Repr

structure Certificate (original : List UInt8) (limits : Limits) where
  review : Review
  decoded : Fields.decodeBytes decodeReview original limits = some review
  valid : review.Valid

def replay (original : List UInt8) (limits : Limits) : Except Failure (Certificate original limits) :=
  match decoded : Fields.decodeBytes decodeReview original limits with
  | none => .error .originalRejected
  | some review =>
    if valid : review.Valid then .ok ⟨review, decoded, valid⟩
    else .error .invalidAuthorityOrReview

/-- Method adapters reconstruct this from their selected statement and actual
native input. The host authenticates the original SHA-256 and observer roles.
Native binding checks equality of the independently selected identifiers and
the byte lengths of both original documents. -/
structure NativeScope where
  scope : Scope
  originals : MethodOriginals
  request : List UInt8
  report : List UInt8

def NativeScope.Matches (native : NativeScope) (selected : MethodOriginals) : Prop :=
  native.originals = selected ∧ native.request.length = selected.request.bytes ∧
    native.report.length = selected.report.bytes

instance (native : NativeScope) (selected : MethodOriginals) : Decidable (native.Matches selected) := by
  unfold NativeScope.Matches
  infer_instance

structure Bound (review : Review) (primary reference : NativeScope) : Prop where
  primary_scope : primary.scope = review.scope
  reference_scope : reference.scope = review.scope
  primary_originals : primary.Matches review.primary
  reference_originals : reference.Matches review.reference

def Certificate.bind (certificate : Certificate original limits) (primary reference : NativeScope) :
    Except Failure {checked : Certificate original limits // Bound checked.review primary reference} :=
  if primaryScope : primary.scope = certificate.review.scope then
    if referenceScope : reference.scope = certificate.review.scope then
      if primaryOriginals : primary.Matches certificate.review.primary then
        if referenceOriginals : reference.Matches certificate.review.reference then
          .ok ⟨certificate, primaryScope, referenceScope, primaryOriginals, referenceOriginals⟩
        else .error .referenceOriginalMismatch
      else .error .primaryOriginalMismatch
    else .error .referenceScopeMismatch
  else .error .primaryScopeMismatch

theorem Certificate.original_document (certificate : Certificate original limits) :
    ∃ value, Grammar.ByteDocument original value ∧ Grammar.Admissible limits original value ∧
      decodeReview value = some certificate.review :=
  Fields.decodeBytes_sound certificate.decoded

theorem Certificate.observational_output_is_descriptive (certificate : Certificate original limits)
    (observed : certificate.review.scope.route = .diagnostic ∨ certificate.review.scope.route = .deviceObservation) :
    certificate.review.authority = .descriptive := by
  rcases observed with diagnostic | device
  · exact certificate.valid.1.trans (congrArg Route.authority diagnostic)
  · exact certificate.valid.1.trans (congrArg Route.authority device)

theorem Certificate.same_subject_separate_reference (certificate : Certificate original limits)
    {primary reference : NativeScope} (bound : Bound certificate.review primary reference) :
    primary.scope = reference.scope ∧ primary.originals.method.digest ≠ reference.originals.method.digest ∧
      primary.originals.observer.digest ≠ reference.originals.observer.digest ∧ primary.originals.report.digest ≠ reference.originals.report.digest := by
  have independent := certificate.valid.2
  rw [← bound.primary_originals.1, ← bound.reference_originals.1] at independent
  exact ⟨bound.primary_scope.trans bound.reference_scope.symm, independent.1, independent.2.1, independent.2.2.1⟩

#print axioms Certificate.original_document
#print axioms Certificate.observational_output_is_descriptive
#print axioms Certificate.same_subject_separate_reference

end GeoLean.Statistics.FrontierClaim
