import GeoLean.Coupling.WaterCarbonMappedCheckpoints

/-! Recover named source mean-error modes from the selected original remap and
receiver registration. The measured basis bytes remain a host premise. -/
namespace GeoLean.Coupling.WaterCarbonMeanErrorRoster

open GeoLean.Coupling.WaterCarbonDonorRates (matchExtensiveContext text?)
open GeoLean.Coupling.WaterCarbonReceiverRates (Rates table?)
open GeoLean.Coupling.WaterCarbonSlabWeights (Selection)
open GeoLean.Coupling.WaterCarbonStockCheckpoints (StockSelection)
open GeoLean.General (SourceIndex)
open GeoLean.Wire GeoLean.Wire.Fields

structure Selected where
  clock : Selection
  remap : SourceIndex
  candidate : SourceIndex
  stock : StockSelection
  native : SourceIndex
  slabWitness : SourceIndex
  reference : SourceIndex
  basis : List SourceIndex

structure Documents where
  link : List UInt8
  remap : List UInt8
  registration : List UInt8
  reference : List UInt8

structure Mode where
  name : String
  kind : String
  amplitudes : Rates
  deriving DecidableEq

structure BoundMode where
  mode : Mode
  basis : SourceIndex
  deriving DecidableEq

private def readKind? (value : Value) : Option String := do
  let kind ← text? value
  guard (kind ∈ ["numerical", "coupling", "observation", "structural", "surrogate", "inference"])
  return kind

private def modeTable? (bits : Nat) (donors : List String) (value : Value) : Option (List Mode) := do
  let .object rows := value | none
  rows.mapM fun (name, row) => do
    guard (!name.isEmpty)
    let fields ← object? ["kind", "amplitudes"] row
    let kind ← field? fields "kind" >>= readKind?
    let sparse ← field? fields "amplitudes" >>= table? bits
    guard (!sparse.isEmpty && sparse.all (fun pair => donors.contains pair.1))
    return ⟨name, kind, donors.map (fun donor => (donor, (sparse.lookup donor).getD 0))⟩

private def functionalModes? (bits : Nat) (donors : List String) (value : Value) : Option (List Mode) := do
  let fields ← object? ["coefficients", "maximum_absolute_error", "source_mean_errors"] value
  field? fields "source_mean_errors" >>= modeTable? bits donors

def decodeLink (selection : Selected) (value : Value) : Option Unit := do
  let fields ← object? ["format", "link_id", "source_case", "destination_case", "transfer_request", "receiver_input"] value
  literal? "scicert-pilot-link-transfer-request/1" (← field? fields "format")
  literal? "L-WATER-CARBON" (← field? fields "link_id")
  literal? "FLOODING" (← field? fields "source_case")
  literal? "CARBON" (← field? fields "destination_case")
  literal? selection.remap.digest (← field? fields "transfer_request")
  literal? selection.clock.support.receiverDeclaration.digest (← field? fields "receiver_input")

def decodeRemap (bits : Nat) (selection : Selected) (donors : List String) (value : Value) : Option (List Mode) := do
  let .object raw := value | none
  let optional := ["alternative_source_fields", "alternative_surrogate_witnesses", "weighted_functionals", "surrogate_witness"]
  let keys := ["format", "domain", "source_grid", "destination_grid", "field", "candidate", "quantity",
    "representation", "unit", "window", "target", "maximum_absolute_error", "linear_functional"]
  let fields ← object? (keys ++ optional.filter (fun key => (field? raw key).isSome)) value
  literal? "scicert-unstructured-transfer-request/2" (← field? fields "format")
  literal? selection.clock.support.donorMesh.digest (← field? fields "source_grid")
  literal? selection.clock.support.receiverMesh.digest (← field? fields "destination_grid")
  literal? selection.clock.support.donorField.digest (← field? fields "field")
  literal? selection.candidate.digest (← field? fields "candidate")
  matchExtensiveContext bits selection.clock fields
  field? fields "linear_functional" >>= functionalModes? bits donors

def decodeReceiver (inputBits arithmeticBits : Nat) (selection : Selected) (donors : List String)
    (value : Value) : Option (List BoundMode) := do
  let _ ← WaterCarbonReceiverRates.decodeRegistration inputBits arithmeticBits selection.clock selection.candidate value
  let .object fields := value | none
  let modes ← field? fields "linear_functional" >>= functionalModes? inputBits donors
  let basis ← field? fields "source_mean_error_basis" >>= object? (modes.map Mode.name)
  let selected ← modes.mapM fun mode => do
    let pin ← field? basis mode.name >>= text?
    let measured ← selection.basis.find? (fun original => original.digest == pin)
    return BoundMode.mk mode measured
  guard (selection.basis.all (fun original => selected.any (fun row => decide (row.basis = original))))
  return selected

private def readIndex? (expected : SourceIndex) (value : Value) : Option Unit := do
  let fields ← object? ["sha256", "bytes"] value
  literal? expected.digest (← field? fields "sha256")
  let size ← field? fields "bytes" >>= natural? expected.bytes
  guard (size = expected.bytes)

private def referenceModes? (bits : Nat) (basis : List SourceIndex) (donors : List String)
    (value : Value) : Option (List BoundMode) := do
  let .object modes := value | none
  modes.mapM fun (name, row) => do
    guard (!name.isEmpty)
    let fields ← object? ["kind", "basis_original", "donor_mean_amplitudes_m3_s",
      "mapped_receiver_mean_coefficients_m3_s", "slabs"] row
    let kind ← field? fields "kind" >>= readKind?
    let basisValue ← field? fields "basis_original"
    let measured ← basis.find? (fun index => (readIndex? index basisValue).isSome)
    let amplitude ← field? fields "donor_mean_amplitudes_m3_s" >>= object? donors
    let dense ← donors.mapM fun donor => do
      return (donor, ← field? amplitude donor >>= rational? bits)
    return ⟨⟨name, kind, dense⟩, measured⟩

def decodeReference (bits : Nat) (selection : Selected) (donors : List String)
    (value : Value) : Option (List BoundMode) := do
  let fields ← object? ["format", "source_mean_error_model", "publication_sha256", "link_graph_sha256",
    "support_context_sha256", "slab_witness_sha256", "native_nominal_projection_sha256", "originals",
    "modes", "checkpoints", "horizon"] value
  literal? "geolean-water-carbon-shared-mean-error-inputs/1" (← field? fields "format")
  literal? "shared-signed-unit-box-per-channel/v1" (← field? fields "source_mean_error_model")
  literal? selection.clock.publication (← field? fields "publication_sha256")
  literal? selection.clock.linkGraph (← field? fields "link_graph_sha256")
  literal? selection.clock.contextDigest (← field? fields "support_context_sha256")
  literal? selection.slabWitness.digest (← field? fields "slab_witness_sha256")
  literal? selection.native.digest (← field? fields "native_nominal_projection_sha256")
  let roles := [("link", selection.clock.support.transferRequest), ("remap", selection.remap),
    ("donor_field", selection.clock.support.donorField), ("stock_candidate", selection.candidate),
    ("stock_registration", selection.clock.support.receiverDeclaration),
    ("configuration", selection.stock.configuration), ("stock_output", selection.stock.output)]
  let originals ← field? fields "originals" >>= object? (roles.map Prod.fst)
  let _ ← roles.mapM fun (name, index) => field? originals name >>= readIndex? index
  field? fields "modes" >>= referenceModes? bits selection.basis donors

structure Checked (limits : Limits) (inputBits arithmeticBits : Nat) (selection : Selected)
    (donors : List String) (raw : Documents) where
  remapModes : List Mode
  receiverModes : List BoundMode
  referenceModes : List BoundMode
  linkDecoded : decodeBytes (decodeLink selection) raw.link limits = some ()
  remapDecoded : decodeBytes (decodeRemap inputBits selection donors) raw.remap limits = some remapModes
  receiverDecoded : decodeBytes (decodeReceiver inputBits arithmeticBits selection donors) raw.registration limits = some receiverModes
  referenceDecoded : decodeBytes (decodeReference inputBits selection donors) raw.reference limits = some referenceModes
  sameRegistered : remapModes.Perm (receiverModes.map BoundMode.mode)
  sameReference : receiverModes.Perm referenceModes

def check (limits : Limits) (inputBits arithmeticBits : Nat) (selection : Selected)
    (donors : List String) (raw : Documents) : Option (Checked limits inputBits arithmeticBits selection donors raw) :=
  if raw.link.length = selection.clock.support.transferRequest.bytes ∧ raw.remap.length = selection.remap.bytes ∧
      raw.registration.length = selection.clock.support.receiverDeclaration.bytes ∧
      raw.reference.length = selection.reference.bytes then
    match hl : decodeBytes (decodeLink selection) raw.link limits,
        hm : decodeBytes (decodeRemap inputBits selection donors) raw.remap limits,
        hr : decodeBytes (decodeReceiver inputBits arithmeticBits selection donors) raw.registration limits,
        hp : decodeBytes (decodeReference inputBits selection donors) raw.reference limits with
    | some (), some remap, some receiver, some reference =>
      if agree : remap.Perm (receiver.map BoundMode.mode) ∧ receiver.Perm reference then
        some ⟨remap, receiver, reference, hl, hm, hr, hp, agree.1, agree.2⟩
      else none
    | _, _, _, _ => none
  else none

theorem Checked.original_remap {limits ib ab selection donors raw}
    (accepted : Checked limits ib ab selection donors raw) :
    ∃ value, Grammar.ByteDocument raw.remap value ∧ Grammar.Admissible limits raw.remap value ∧
      decodeRemap ib selection donors value = some accepted.remapModes :=
  decodeBytes_sound accepted.remapDecoded

theorem Checked.original_registration {limits ib ab selection donors raw}
    (accepted : Checked limits ib ab selection donors raw) :
    ∃ value, Grammar.ByteDocument raw.registration value ∧ Grammar.Admissible limits raw.registration value ∧
      decodeReceiver ib ab selection donors value = some accepted.receiverModes :=
  decodeBytes_sound accepted.receiverDecoded

theorem Checked.roster_agrees {limits ib ab selection donors raw}
    (accepted : Checked limits ib ab selection donors raw) :
    accepted.remapModes.Perm (accepted.receiverModes.map BoundMode.mode) ∧
      accepted.receiverModes.Perm accepted.referenceModes :=
  ⟨accepted.sameRegistered, accepted.sameReference⟩

theorem Checked.original_reference {limits ib ab selection donors raw}
    (accepted : Checked limits ib ab selection donors raw) :
    ∃ value, Grammar.ByteDocument raw.reference value ∧ Grammar.Admissible limits raw.reference value ∧
      decodeReference ib selection donors value = some accepted.referenceModes :=
  decodeBytes_sound accepted.referenceDecoded

#print axioms Checked.original_remap
#print axioms Checked.original_registration
#print axioms Checked.roster_agrees
#print axioms Checked.original_reference

end GeoLean.Coupling.WaterCarbonMeanErrorRoster
