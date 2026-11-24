import GeoLean.Coupling.WaterCarbonDonorRates

/-! The original receiver registration selects a whole active-cell mean over
each measured support. Check the complete horizon functional before computing
the candidate amount. Scheduled checkpoint comparisons use these amounts. -/
namespace GeoLean.Coupling.WaterCarbonReceiverRates

open GeoLean.Coupling.WaterCarbonDonorRates
  (CellSupport text? supportRow? matchExtensiveContext measuredSupport?)
open GeoLean.Coupling.WaterCarbonSlabWeights (Selection Slab TimeIndexedSelection)
open GeoLean.General (SourceIndex)
open GeoLean.Wire GeoLean.Wire.Fields

abbrev Rates := List (String × ℚ)

def table? (bits : Nat) (value : Value) : Option Rates := do
  let .object rows := value | none
  rows.mapM fun (cell, amount) => return (cell, ← rational? bits amount)

private def row? (bits : Nat) (value : Value) : Option (String × ℚ) := do
  let fields ← object? ["cell", "value"] value
  let name ← field? fields "cell" >>= text?
  guard (!name.isEmpty)
  return (name, ← field? fields "value" >>= rational? bits)

def decodeCandidate (bits : Nat) (selected : Selection) (value : Value) : Option Rates := do
  let fields ← object? ["format", "destination_grid", "source_field", "rows",
    "quantity", "representation", "unit", "window"] value
  literal? "scicert-spacetime-cell-candidate/1" (← field? fields "format")
  literal? selected.support.receiverMesh.digest (← field? fields "destination_grid")
  literal? selected.support.donorField.digest (← field? fields "source_field")
  matchExtensiveContext bits selected fields
  field? fields "rows" >>= array? (row? bits)

structure Registration where
  target : CellSupport
  functionalSupport : List CellSupport
  coefficients : Rates
  weightedFunctionals : Option Value

private def readSupport? (bits : Nat) (value : Value) : Option (List CellSupport) := do
  let .object rows := value | none
  rows.mapM fun (name, support) => supportRow? bits name support

def decodeRegistration (inputBits arithmeticBits : Nat) (selected : Selection)
    (candidate : SourceIndex) (value : Value) : Option Registration := do
  let .object raw := value | none
  let optional := ["surrogate_witness", "alternative_surrogate_witnesses", "weighted_functionals"]
  let keys := ["format", "candidate", "destination_grid", "target_support", "quantity", "representation",
    "unit", "frame", "time_datum", "window", "target", "linear_functional", "functional_target_supports",
    "alternative_source_fields", "source_mean_error_basis"]
  let fields ← object? (keys ++ optional.filter (fun key => (field? raw key).isSome)) value
  literal? "scicert-water-carbon-receiver-input/2" (← field? fields "format")
  literal? selected.support.receiverMesh.digest (← field? fields "destination_grid")
  literal? candidate.digest (← field? fields "candidate")
  literal? selected.frame (← field? fields "frame")
  literal? selected.timeDatum (← field? fields "time_datum")
  matchExtensiveContext inputBits selected fields
  let target ← field? fields "target" >>= text?
  let targetSupport ← field? fields "target_support" >>= supportRow? arithmeticBits target
  let functional ← field? fields "linear_functional" >>=
    object? ["coefficients", "maximum_absolute_error", "source_mean_errors"]
  let tolerance ← field? functional "maximum_absolute_error" >>= rational? inputBits
  guard (0 ≤ tolerance)
  return ⟨targetSupport, ← field? fields "functional_target_supports" >>= readSupport? arithmeticBits,
    ← field? functional "coefficients" >>= table? inputBits, field? fields "weighted_functionals"⟩

structure Reference where
  support : List CellSupport
  means : Rates
  amounts : Rates
  horizon : ℚ

def decodeReference (bits : Nat) (selected : Selection) (candidate : SourceIndex)
    (value : Value) : Option Reference := do
  let fields ← object? ["format", "candidate_sha256", "registration_sha256", "full_geometry_sha256",
    "support_context_sha256", "receiver_support", "receiver_cell_mean_discharge_m3_s",
    "candidate_volume_by_receiver_m3", "horizon_candidate_volume_m3"] value
  literal? "geolean-water-carbon-receiver-reference/1" (← field? fields "format")
  literal? candidate.digest (← field? fields "candidate_sha256")
  literal? selected.support.receiverDeclaration.digest (← field? fields "registration_sha256")
  literal? selected.support.overlapAreas.digest (← field? fields "full_geometry_sha256")
  literal? selected.contextDigest (← field? fields "support_context_sha256")
  return ⟨← field? fields "receiver_support" >>= readSupport? bits,
    ← field? fields "receiver_cell_mean_discharge_m3_s" >>= table? bits,
    ← field? fields "candidate_volume_by_receiver_m3" >>= table? bits,
    ← field? fields "horizon_candidate_volume_m3" >>= rational? bits⟩

structure Reconstruction where
  support : List CellSupport
  amounts : Rates
  horizon : ℚ

def reconstruct (selected : Selection) (slabs : List Slab) (means : Rates)
    (registered : Registration) : Option Reconstruction := do
  let active := (slabs.flatMap (fun slab => slab.areas.receivers.map Prod.fst)).eraseDups
  let names := means.map Prod.fst
  guard (names.Nodup ∧ names.Perm active)
  let support ← names.mapM (measuredSupport? slabs (fun slab => slab.areas.receivers))
  guard (registered.target ∈ support ∧ registered.functionalSupport.Perm support)
  let opening ← selected.knots.head?
  let closing ← selected.knots.getLast?
  let width := closing - opening
  guard (0 < width)
  let coefficients := support.map fun row => (row.cell, row.activeDuration / width)
  guard (registered.coefficients.Perm coefficients)
  let amounts := (support.zip means).map fun row => (row.1.cell, row.1.activeDuration * row.2.2)
  let horizon := (amounts.map Prod.snd).sum
  let weighted ← registered.coefficients.mapM fun (name, coefficient) => do
    let mean ← means.lookup name
    return coefficient * mean
  guard (width * weighted.sum = horizon)
  return ⟨support, amounts, horizon⟩

def Reconstruction.agrees (derived : Reconstruction) (means : Rates) (reference : Reference) : Prop :=
  derived.support.Perm reference.support ∧ means.Perm reference.means ∧
    derived.amounts.Perm reference.amounts ∧ derived.horizon = reference.horizon

instance (derived : Reconstruction) (means : Rates) (reference : Reference) :
    Decidable (derived.agrees means reference) := by
  unfold Reconstruction.agrees
  infer_instance

structure Checked (limits : Limits) (inputBits arithmeticBits : Nat) (selected : Selection)
    (candidate : SourceIndex) (registrationRaw candidateRaw referenceRaw : List UInt8)
    (slabs : List Slab) where
  registered : Registration
  means : Rates
  reference : Reference
  result : Reconstruction
  registrationDecoded : decodeBytes (decodeRegistration inputBits arithmeticBits selected candidate)
    registrationRaw limits = some registered
  candidateDecoded : decodeBytes (decodeCandidate inputBits selected) candidateRaw limits = some means
  referenceDecoded : decodeBytes (decodeReference arithmeticBits selected candidate) referenceRaw limits =
    some reference
  reconstructed : reconstruct selected slabs means registered = some result
  agreement : result.agrees means reference

def check (limits : Limits) (inputBits arithmeticBits : Nat) (selected : Selection)
    (candidate : SourceIndex) (registrationRaw candidateRaw referenceRaw : List UInt8)
    (slabs : List Slab) :
    Option (Checked limits inputBits arithmeticBits selected candidate registrationRaw candidateRaw referenceRaw slabs) :=
  if registrationRaw.length = selected.support.receiverDeclaration.bytes ∧ candidateRaw.length = candidate.bytes then
    match registration : decodeBytes (decodeRegistration inputBits arithmeticBits selected candidate)
      registrationRaw limits, candidateBytes : decodeBytes (decodeCandidate inputBits selected) candidateRaw limits,
      reference : decodeBytes (decodeReference arithmeticBits selected candidate) referenceRaw limits with
    | some registered, some means, some expected =>
      match derived : reconstruct selected slabs means registered with
      | none => none
      | some result =>
        if agreement : result.agrees means expected then
          some ⟨registered, means, expected, result, registration, candidateBytes, reference, derived, agreement⟩
        else none
    | _, _, _ => none
  else none

structure CheckedInput (gl : Limits) (gb : Nat) (selected : TimeIndexedSelection)
    (geometryRaw : List UInt8) (dl : Limits) (dib dab : Nat) (fieldRaw donorReference : List UInt8)
    (limits : Limits) (inputBits arithmeticBits : Nat)
    (candidate : SourceIndex) (registrationRaw candidateRaw referenceRaw : List UInt8) where
  donor : WaterCarbonDonorRates.CheckedInput gl gb selected geometryRaw dl dib dab fieldRaw donorReference
  receiver : Checked limits inputBits arithmeticBits selected.clock candidate
    registrationRaw candidateRaw referenceRaw donor.geometry.slabs

def checkWithDonor {gl gb selected geometryRaw dl dib dab fieldRaw donorReference}
    (donorResult : Option (WaterCarbonDonorRates.CheckedInput gl gb selected geometryRaw dl dib dab fieldRaw donorReference))
    (limits : Limits) (inputBits arithmeticBits : Nat)
    (candidate : SourceIndex) (registrationRaw candidateRaw referenceRaw : List UInt8) :
    Option (CheckedInput gl gb selected geometryRaw dl dib dab fieldRaw donorReference
      limits inputBits arithmeticBits candidate registrationRaw candidateRaw referenceRaw) := do
  let donor ← donorResult
  let receiver ← check limits inputBits arithmeticBits selected.clock candidate
    registrationRaw candidateRaw referenceRaw donor.geometry.slabs
  return ⟨donor, receiver⟩

theorem Checked.original_registration {limits ib ab selected candidate rr cr fr slabs}
    (result : Checked limits ib ab selected candidate rr cr fr slabs) :
    ∃ value, Grammar.ByteDocument rr value ∧ Grammar.Admissible limits rr value ∧
      decodeRegistration ib ab selected candidate value = some result.registered :=
  decodeBytes_sound result.registrationDecoded

theorem Checked.original_candidate {limits ib ab selected candidate rr cr fr slabs}
    (result : Checked limits ib ab selected candidate rr cr fr slabs) :
    ∃ value, Grammar.ByteDocument cr value ∧ Grammar.Admissible limits cr value ∧
      decodeCandidate ib selected value = some result.means :=
  decodeBytes_sound result.candidateDecoded

theorem Checked.horizon_correspondence {limits ib ab selected candidate rr cr fr slabs}
    (result : Checked limits ib ab selected candidate rr cr fr slabs) :
    reconstruct selected slabs result.means result.registered = some result.result ∧
      result.result.support.Perm result.reference.support ∧
      result.result.amounts.Perm result.reference.amounts ∧ result.result.horizon = result.reference.horizon :=
  ⟨result.reconstructed, result.agreement.1, result.agreement.2.2.1, result.agreement.2.2.2⟩

#print axioms Checked.original_registration
#print axioms Checked.original_candidate
#print axioms Checked.horizon_correspondence

end GeoLean.Coupling.WaterCarbonReceiverRates
