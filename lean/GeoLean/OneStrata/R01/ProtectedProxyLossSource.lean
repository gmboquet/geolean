import GeoLean.Statistics.FiniteFittedLikelihood
import GeoLean.Wire.Fields
import GeoLean.Wire.Graph.EnvelopeTypes

/-! The missing-protected-unit case of the OneStrata R01 proxy endpoint.
The verifier recomputes the full-event loss bounds from the fit-only report
and its original count acquisitions. The observed-event likelihood bounds,
event membership and authentication of the supplied digests are premises. -/
namespace GeoLean.OneStrata.R01.ProtectedProxyLossSource

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.UQ.AffinePolygonMoments (Band)
open GeoLean.UQ.CalibratedPosteriorBounds (Contains)
open GeoLean.Statistics.FiniteFittedLikelihood (envelope)
open MeasureTheory Set

structure Original where
  measuredDigest : String
  bytes : List UInt8

structure ProtectedCount where
  id : String
  acquisition : String
  event : String
  unit : String
  family : String
  role : String
  deriving DecidableEq

structure Selected where
  request : String
  result : String
  endpoint : String
  protectedRoster : List (String × String)

structure Originals where
  request : Original
  result : Original
  endpoint : Original
  counts : List Original

structure LossProjection where
  candidate : Band
  reference : Band
  observedContrast : Option Band
  retainedUnits : List String
  missingUnits : List String
  deriving DecidableEq, Repr

private def text? : Value → Option String
  | .string s => some s
  | _ => none

private def entry? (name : String) : Value → Option Value
  | .object fields => field? fields name
  | _ => none

private def matching (p : Prop) [Decidable p] : Option Unit :=
  if p then some () else none

private def digest? (value : Value) : Option String := do
  let digest ← text? value
  matching (Graph.digestSyntax digest = true)
  return digest

private def atText (value : Value) (name : String) : Option String :=
  entry? name value >>= text?

private def pair? {α : Type} (decode : Value → Option α) : Value → Option (α × α)
  | .array [a, b] => Prod.mk <$> decode a <*> decode b
  | _ => none

private def register? (value : Value) : Option ProtectedCount := do
  let fields ← object? ["id", "acquisition", "event", "unit", "family", "role"] value
  let role ← field? fields "role" >>= text?
  matching (role ∈ ["heldout", "fit", "tuned"])
  return ⟨← field? fields "id" >>= text?, ← field? fields "acquisition" >>= digest?,
    ← field? fields "event" >>= text?, ← field? fields "unit" >>= text?,
    ← field? fields "family" >>= text?, role⟩

private def countMissing? (spec : ProtectedCount) (acquisition report : Value) : Option Bool := do
  let row ← object? ["format", "id", "event", "unit", "family", "effort", "status", "count"] acquisition
  let observed ← object? ["source", "event", "unit", "family", "effort", "status", "count", "role"] report
  let get := field? row
  let reported := field? observed
  get "format" >>= literal? "scicert-proxy-count-acquisition/1"
  get "id" >>= literal? spec.id
  reported "source" >>= literal? spec.acquisition
  reported "role" >>= literal? "heldout"
  let identities := [("event", spec.event), ("unit", spec.unit), ("family", spec.family)]
  matching (identities.all (fun (key, value) =>
    get key == some (.string value) && reported key == some (.string value)) = true)
  matching (["effort", "status", "count"].all (fun key => get key == reported key) = true)
  let effort ← get "effort" >>= natural? 64
  let status ← get "status" >>= text?
  match ← get "count" with
  | .null =>
    matching ((status = "missing" ∧ 0 < effort) ∨ (status = "unsurveyed" ∧ effort = 0))
    return true
  | raw =>
    let (lo, hi) ← pair? (natural? effort) raw
    matching (0 < effort ∧ lo ≤ hi ∧
      ((lo = hi ∧ status = "count") ∨ (lo < hi ∧ status = "interval-censored")))
    return false

private def band? (lower upper : ℚ) (value : Value) : Option Band := do
  let (lo, hi) ← pair? (rational? 8192) value
  matching (lower ≤ lo ∧ lo ≤ hi ∧ hi ≤ upper)
  return (lo, hi)

private def hull? (lower upper : ℚ) (value : Option Value) : Option (Option Band) := do
  match value with
  | none => return none
  | some record =>
    let first :: rest ← entry? "intervals" record >>= array? (band? lower upper) | none
    return some (envelope first rest)

def fullEventLoss : Option Band → Band
  | none => (0, 1)
  | some observed => (1 - observed.2, 1)

/-- A complete event is a subset of the event for the observed acquisitions. -/
theorem fullEventLoss_encloses {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {complete observed : Set Ω} (subset : complete ⊆ observed)
    (likelihood : Option Band)
    (bound : ∀ row, likelihood = some row → Contains row (μ.real observed)) :
    Contains (fullEventLoss likelihood) (1 - μ.real complete) := by
  have nonnegative : 0 ≤ μ.real complete := measureReal_nonneg
  cases likelihood with
  | none =>
    have one : μ.real complete ≤ 1 :=
      (measureReal_mono (μ := μ) (subset_univ complete)).trans (by simp)
    simpa only [fullEventLoss, Contains, Rat.cast_zero, Rat.cast_one, sub_nonneg,
      sub_le_self_iff] using And.intro one nonnegative
  | some band =>
    have upper := (measureReal_mono (μ := μ) subset).trans (bound band rfl).2
    simpa only [fullEventLoss, Contains, Rat.cast_sub, Rat.cast_one, sub_le_sub_iff_left,
      sub_le_self_iff] using And.intro upper nonnegative

structure Computed where
  candidateLikelihood : Option Band
  referenceLikelihood : Option Band
  observedContrast : Option Band
  retainedUnits : List String
  missingUnits : List String

def Computed.projection (c : Computed) : LossProjection :=
  ⟨fullEventLoss c.candidateLikelihood, fullEventLoss c.referenceLikelihood,
    c.observedContrast, c.retainedUnits, c.missingUnits⟩

private def sortedUnits (units : List String) : List String :=
  units.eraseDups.mergeSort (· ≤ ·)

private def derive (selected : Selected) (original : Originals) (limits : Limits) :
    Option (Computed × Value × String × String) := do
  matching (original.request.measuredDigest = selected.request ∧
    original.result.measuredDigest = selected.result ∧ original.endpoint.measuredDigest = selected.endpoint)
  let request ← decodeBytes some original.request.bytes limits
  let result ← decodeBytes some original.result.bytes limits
  let endpoint ← decodeBytes some original.endpoint.bytes limits
  entry? "format" request >>= literal? "scicert-chronology-proxy-request/1"
  entry? "format" result >>= literal? "scicert-chronology-proxy-result/1"
  entry? "chronology_support" request >>= literal? "fit"
  entry? "chronology_support" result >>= literal? "fit"
  entry? "request_sha256" result >>= literal? selected.request
  let requestId ← atText request "request_id"
  entry? "request_id" result >>= literal? requestId
  let chronologyResolution ← atText result "chronology_resolution"
  entry? "chronology_resolution" endpoint >>= literal? chronologyResolution
  matching (entry? "declared_heldout_families_disjoint" result = some (.bool true))
  let context := [("chronology", "chronology_sha256"), ("responses", "climate_response_sha256"),
    ("process", "observation_process_sha256")]
  let _ ← context.mapM fun (source, reported) => do
    let digest ← entry? source request >>= digest?
    entry? reported result >>= literal? digest
  let (candidate, reference) ← entry? "comparison" request >>= pair? text?
  matching (candidate ≠ reference)
  let comparison ← entry? "comparison" result
  entry? "left" comparison >>= literal? candidate
  entry? "right" comparison >>= literal? reference
  let register ← entry? "observations" request >>= array? register?
  matching ((register.map ProtectedCount.id).Nodup ∧ register.length ≤ 64)
  let heldout := register.filter (fun row => row.role == "heldout")
  let exposed := register.filter (fun row => row.role != "heldout")
  matching (heldout.all (fun row =>
    exposed.all (fun other => row.family != other.family && row.unit != other.unit)) = true)
  let roster := heldout.map (fun row => (row.id, row.acquisition))
  matching (List.Perm roster selected.protectedRoster ∧
    List.Perm (original.counts.map Original.measuredDigest) (roster.map Prod.snd))
  let .object observations ← entry? "observations" result | none
  let released := observations.filter (fun (_, row) => atText row "role" == some "heldout")
  matching (List.Perm (released.map Prod.fst) (heldout.map ProtectedCount.id))
  let classified ← heldout.mapM fun spec => do
    let asset ← original.counts.find? (fun a => a.measuredDigest == spec.acquisition)
    let acquisition ← decodeBytes some asset.bytes limits
    let reported ← released.lookup spec.id
    let missing ← countMissing? spec acquisition reported
    return (spec.unit, missing)
  let missing := sortedUnits ((classified.filter Prod.snd).map Prod.fst)
  matching (missing ≠ [])
  let table ← entry? "likelihood" result >>= entry? "heldout"
  let left ← hull? 0 1 (entry? candidate table)
  let right ← hull? 0 1 (entry? reference table)
  let differences ← entry? "paired_likelihood_difference" comparison
  let contrast ← hull? (-1) 1 (entry? "heldout" differences)
  matching (left.isSome = right.isSome ∧ left.isSome = contrast.isSome)
  matching (left.isSome = false ∨ classified.any (fun (_, missing) => !missing) = true)
  return (⟨left, right, contrast, sortedUnits (classified.map Prod.fst), missing⟩,
    endpoint, candidate, reference)

private def declaredProjection (endpoint : Value) (candidate reference : String) :
    Option LossProjection := do
  entry? "loss" endpoint >>= literal? "ONE_MINUS_HELDOUT_EVENT_PROBABILITY"
  entry? "candidate_model" endpoint >>= literal? candidate
  entry? "reference_model" endpoint >>= literal? reference
  let contrast ← entry? "observed_subset_paired_likelihood_difference" endpoint
  return ⟨← entry? "candidate_normalized_error" endpoint >>= band? 0 1,
    ← entry? "reference_normalized_error" endpoint >>= band? 0 1,
    ← match contrast with | .null => some none | value => some <$> band? (-1) 1 value,
    ← entry? "retained_units" endpoint >>= array? text?,
    ← entry? "missing_units" endpoint >>= array? text?⟩

structure Checked (selected : Selected) (original : Originals) (limits : Limits) where
  countsAndLikelihood : Computed
  endpoint : Value
  candidate : String
  reference : String
  original_exact : derive selected original limits =
    some (countsAndLikelihood, endpoint, candidate, reference)
  reported : LossProjection
  reported_exact : declaredProjection endpoint candidate reference = some reported
  projection_eq : reported = countsAndLikelihood.projection

inductive Failure where
  | originalRejected
  | endpointRejected
  | endpointMismatch
  deriving DecidableEq, Repr

def check (selected : Selected) (original : Originals) (limits : Limits) :
    Except Failure (Checked selected original limits) :=
  match decoded : derive selected original limits with
  | none => .error .originalRejected
  | some (values, endpoint, candidate, reference) =>
    match projected : declaredProjection endpoint candidate reference with
    | none => .error .endpointRejected
    | some reported =>
      if equal : reported = values.projection then
        .ok ⟨values, endpoint, candidate, reference, decoded, reported, projected, equal⟩
      else .error .endpointMismatch

theorem Checked.reportedLoss_sound {selected original limits}
    (checked : Checked selected original limits) {Ω : Type*} [MeasurableSpace Ω]
    (candidateLaw referenceLaw : Measure Ω) [IsProbabilityMeasure candidateLaw]
    [IsProbabilityMeasure referenceLaw] {complete observed : Set Ω} (subset : complete ⊆ observed)
    (candidateBound : ∀ row, checked.countsAndLikelihood.candidateLikelihood = some row →
      Contains row (candidateLaw.real observed))
    (referenceBound : ∀ row, checked.countsAndLikelihood.referenceLikelihood = some row →
      Contains row (referenceLaw.real observed)) :
    Contains checked.reported.candidate (1 - candidateLaw.real complete) ∧
      Contains checked.reported.reference (1 - referenceLaw.real complete) := by
  rw [checked.projection_eq]
  exact ⟨fullEventLoss_encloses candidateLaw subset _ candidateBound,
    fullEventLoss_encloses referenceLaw subset _ referenceBound⟩

#print axioms fullEventLoss_encloses
#print axioms Checked.reportedLoss_sound
end GeoLean.OneStrata.R01.ProtectedProxyLossSource
