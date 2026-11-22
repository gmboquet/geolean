import GeoLean.FEM.SourceWitness
import GeoLean.Wire.Fields

/-! Independent strict decoding of original FEM packet/request bytes. The
mathematical claim is fixed by the separately decoded model and candidate;
finite witness checks prove that actual claim rather than a host JSON echo. -/
namespace GeoLean.FEM.Source.Wire
open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.FEM.SimplexIntegration

def decodeModel (bits d : Nat) (value : Value) : Option Model := do
  if d≠1 ∧ d≠2 then none else do
    let fields ← object? ["dimension","coordinate_system","points","cells","loads","diffusion"] value
    let dimension ← natural? 3 (← field? fields "dimension")
    if dimension≠d+1 then none else do
      literal? "normalized-cartesian/v1" (← field? fields "coordinate_system")
      let points ← array? (array? (rational? bits)) (← field? fields "points")
      let cells ← array? (array? (natural? 100000)) (← field? fields "cells")
      let loads ← array? (rational? bits) (← field? fields "loads")
      let diffusion ← rational? bits (← field? fields "diffusion")
      some ⟨points,cells,loads,diffusion⟩

def decodeCandidate (bits : Nat) (value : Value) : Option Candidate := do
  let fields ← object? ["nodal_values"] value
  some ⟨← array? (rational? bits) (← field? fields "nodal_values")⟩

def decodePlane (bits : Nat) (value : Value) : Option Plane := do
  let fields ← object? ["normal","level"] value
  some ⟨← array? (rational? bits) (← field? fields "normal"),← rational? bits (← field? fields "level")⟩

def decodeGeometry (bits : Nat) (value : Value) : Option Geometry := do
  let fields ← object? ["separations","mates","permutations","boundary_separations","slab"] value
  let separations ← array? (array? (decodePlane bits)) (← field? fields "separations")
  let mates ← array? (natural? 1000000) (← field? fields "mates")
  let permutations ← array? (array? (natural? 3)) (← field? fields "permutations")
  let boundary ← array? (array? (decodePlane bits)) (← field? fields "boundary_separations")
  let slab ← object? ["lower","upper"] (← field? fields "slab")
  let lower ← rational? bits (← field? slab "lower")
  let upper ← rational? bits (← field? slab "upper")
  some ⟨separations,mates,permutations,boundary,lower,upper⟩

def decodeWitness (bits : Nat) (value : Value) : Option Witness := do
  let fields ← object? ["geometry","gradients","conormals","flux_constants","flux_drifts","energy_radius"] value
  let geometry ← decodeGeometry bits (← field? fields "geometry")
  let gradients ← array? (array? (rational? bits)) (← field? fields "gradients")
  let conormals ← array? (array? (rational? bits)) (← field? fields "conormals")
  let constants ← array? (array? (rational? bits)) (← field? fields "flux_constants")
  let drifts ← array? (rational? bits) (← field? fields "flux_drifts")
  let radius ← rational? bits (← field? fields "energy_radius")
  some ⟨geometry,gradients,conormals,constants,drifts,radius⟩

structure Packet where
  model : Model
  candidate : Candidate
  witness : Witness
  deriving DecidableEq

def decodePacket (bits d : Nat) (value : Value) : Option Packet := do
  let fields ← object? ["format","model","candidate","witness"] value
  literal? "scicert-fem-energy-certificate/0.1" (← field? fields "format")
  some ⟨← decodeModel bits d (← field? fields "model"),
    ← decodeCandidate bits (← field? fields "candidate"),← decodeWitness bits (← field? fields "witness")⟩

def decodeClaim (bits d : Nat) (value : Value) : Option Claim := do
  let fields ← object? ["format","model","candidate","energy_radius"] value
  literal? "scicert-fem-energy-claim/0.1" (← field? fields "format")
  some ⟨← decodeModel bits d (← field? fields "model"),
    ← decodeCandidate bits (← field? fields "candidate"),← rational? bits (← field? fields "energy_radius")⟩

theorem decodeClaim_supported_dimension {bits d source requested}
    (decoded : decodeClaim bits d source = some requested) : d = 1 ∨ d = 2 := by
  by_contra outside
  have neither := not_or.mp outside
  have refused : decodeClaim bits d source = none := by
    simp [decodeClaim, decodeModel, neither]
  rw [refused] at decoded
  contradiction

def Meaning (packet request : List UInt8) (limits : Limits) (bits d : Nat) (requested : Claim) : Prop :=
  ∃ source goal data,
    Grammar.ByteDocument packet source ∧ Grammar.Admissible limits packet source ∧
    decodePacket bits d source=some data ∧
    Grammar.ByteDocument request goal ∧ Grammar.Admissible limits request goal ∧
    decodeClaim bits d goal=some requested ∧ data.model=requested.model ∧ data.candidate=requested.candidate ∧
    data.witness.Valid data.model data.candidate d ∧ data.witness.radius≤requested.radius

structure OriginalCertificate (packet request : List UInt8) (limits : Limits) (bits d : Nat)
    (requested : Claim) where
  data : Packet
  packet_decoded : decodeBytes (decodePacket bits d) packet limits=some data
  request_decoded : decodeBytes (decodeClaim bits d) request limits=some requested
  exact_model : data.model=requested.model
  exact_candidate : data.candidate=requested.candidate
  numeric_valid : data.witness.Valid data.model data.candidate d
  radius_widening : data.witness.radius≤requested.radius

theorem OriginalCertificate.source_meaning {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    Meaning packet request limits bits d requested := by
  obtain ⟨source,grammar,resources,decoded⟩ := decodeBytes_sound certificate.packet_decoded
  obtain ⟨goal,goalGrammar,goalResources,goalDecoded⟩ := decodeBytes_sound certificate.request_decoded
  exact ⟨source,goal,certificate.data,grammar,resources,decoded,goalGrammar,goalResources,goalDecoded,
    certificate.exact_model,certificate.exact_candidate,certificate.numeric_valid,certificate.radius_widening⟩

theorem meaning_sound {packet request limits bits d requested}
    (meaning : Meaning packet request limits bits d requested) : requested.Holds d := by
  obtain ⟨_,_,data,_,_,_,_,_,_,model,candidate,valid,widening⟩ := meaning
  simpa only [model,candidate] using Witness.sound valid widening

theorem OriginalCertificate.sound {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    Meaning packet request limits bits d requested ∧ requested.Holds d :=
  ⟨certificate.source_meaning,meaning_sound certificate.source_meaning⟩

theorem OriginalCertificate.supported_dimension {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) : d + 1 = 2 ∨ d + 1 = 3 := by
  obtain ⟨_, _, _, decoded⟩ := decodeBytes_sound certificate.request_decoded
  rcases decodeClaim_supported_dimension decoded with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem OriginalCertificate.computed_residual_bound {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    0 ≤ requested.radius ∧
      requested.model.diffusion⁻¹ * certificate.data.witness.residualSquared requested.model d ≤
        requested.radius ^ 2 := by
  have checked := Witness.facts certificate.numeric_valid
  refine ⟨checked.nonnegative.trans certificate.radius_widening, ?_⟩
  rw [← certificate.exact_model]
  exact checked.bound.trans (pow_le_pow_left₀ checked.nonnegative certificate.radius_widening 2)

/-- Recover the unique weak solution of the original problem from the checked geometry and coercivity. -/
theorem OriginalCertificate.oracle_free_weak_solution {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    Meaning packet request limits bits d requested ∧ requested.Holds d ∧
      ∃ good : requested.model.Good d, (requested.model.problem good).Defined := by
  have checked := certificate.sound
  refine ⟨checked.1, checked.2, ?_⟩
  obtain ⟨good, _, _, _, _, ⟨slab⟩, _⟩ := checked.2
  exact ⟨good, (slab.stable (requested.model.diffusion : ℝ) requested.model.load
    (requested.model.positive good)).defined⟩

/-- The actual realized mesh contains every original vertex and one load per original cell. -/
theorem OriginalCertificate.realized_mesh_exact {packet request limits bits d requested}
    (certificate : OriginalCertificate packet request limits bits d requested) :
    ∃ good : requested.model.Good d,
      0 < requested.model.cellCount ∧ requested.model.loads.length = requested.model.cellCount ∧
      (∀ (cell : Fin requested.model.cellCount) (vertex : Fin (d + 2)) (coordinate : Fin (d + 1)),
        ((requested.model.mesh good).cell cell).vertex vertex coordinate =
          (requested.model.vertices d cell vertex coordinate : ℝ)) ∧
      (requested.model.problem good).Defined ∧ requested.Holds d := by
  obtain ⟨good, _, _, _, _, ⟨slab⟩, _⟩ := certificate.sound.2
  obtain ⟨_, cells, _, _, _, loads⟩ := good.1
  refine ⟨good, cells, loads, ?_, (slab.stable (requested.model.diffusion : ℝ) requested.model.load
    (requested.model.positive good)).defined, certificate.sound.2⟩
  intro cell vertex coordinate
  rw [requested.model.source_cell good cell, Cell.ofRationalVertices_vertex]
  rfl

inductive ReplayRefusal where
  | request | packet | differentProblem | numerical | radius
  deriving DecidableEq, Repr

/-- Classify exact model, witness and radius checks after the two byte decodes. -/
def checkDecoded {packet request limits bits d requested data}
    (packetRead : decodeBytes (decodePacket bits d) packet limits = some data)
    (requestRead : decodeBytes (decodeClaim bits d) request limits = some requested) :
    Except ReplayRefusal (OriginalCertificate packet request limits bits d requested) :=
  if exactProblem : data.model = requested.model ∧ data.candidate = requested.candidate then
    if numeric : data.witness.Valid data.model data.candidate d then
      if widening : data.witness.radius ≤ requested.radius then
        .ok ⟨data, packetRead, requestRead, exactProblem.1, exactProblem.2, numeric, widening⟩
      else .error .radius
    else .error .numerical
  else .error .differentProblem

/-- Check the original independent claim and witness bytes, with no exact solution input. -/
def replay (packet request : List UInt8) (limits : Limits) (bits d : Nat) :
    Except ReplayRefusal (Σ requested, OriginalCertificate packet request limits bits d requested) :=
  match requestRead : decodeBytes (decodeClaim bits d) request limits with
  | none => .error .request
  | some requested =>
    match packetRead : decodeBytes (decodePacket bits d) packet limits with
    | none => .error .packet
    | some _ =>
      (checkDecoded packetRead requestRead).map fun certificate => ⟨requested, certificate⟩

theorem replay_decoded_inputs {packet request limits bits d requested data}
    (packetRead : decodeBytes (decodePacket bits d) packet limits = some data)
    (requestRead : decodeBytes (decodeClaim bits d) request limits = some requested) :
    replay packet request limits bits d =
      (checkDecoded packetRead requestRead).map (fun certificate => ⟨requested, certificate⟩) := by
  unfold replay
  split
  · rename_i absent
    rw [requestRead] at absent
    contradiction
  · rename_i actual actualRead
    have same := Option.some.inj (actualRead.symm.trans requestRead)
    subst actual
    split
    · rename_i absent
      rw [packetRead] at absent
      contradiction
    · rename_i actual actualRead
      have same := Option.some.inj (actualRead.symm.trans packetRead)
      subst actual
      rfl

theorem replay_of_checked_inputs {packet request limits bits d requested data}
    (packetRead : decodeBytes (decodePacket bits d) packet limits = some data)
    (requestRead : decodeBytes (decodeClaim bits d) request limits = some requested)
    (exactModel : data.model = requested.model) (exactCandidate : data.candidate = requested.candidate)
    (numeric : data.witness.Valid data.model data.candidate d) (widening : data.witness.radius ≤ requested.radius) :
    (replay packet request limits bits d).toOption.isSome = true := by
  have exactProblem : data.model = requested.model ∧ data.candidate = requested.candidate :=
    ⟨exactModel, exactCandidate⟩
  rw [replay_decoded_inputs packetRead requestRead, checkDecoded, dif_pos exactProblem, dif_pos numeric,
    dif_pos widening]
  rfl

#print axioms GeoLean.FEM.Source.Wire.OriginalCertificate.source_meaning
#print axioms GeoLean.FEM.Source.Wire.meaning_sound
#print axioms GeoLean.FEM.Source.Wire.OriginalCertificate.sound
#print axioms decodeClaim_supported_dimension
#print axioms OriginalCertificate.supported_dimension
#print axioms OriginalCertificate.computed_residual_bound
#print axioms OriginalCertificate.oracle_free_weak_solution
#print axioms OriginalCertificate.realized_mesh_exact
#print axioms replay_decoded_inputs
#print axioms replay_of_checked_inputs
end GeoLean.FEM.Source.Wire
