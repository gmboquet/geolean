import GeoLean.FEM.MixedSquareQoI

/-! Source-bound certification of the selected mixed two-cell FEM report.
The numerical result and the separate original request must agree on the
model, material, boundary treatment and output functional. -/
namespace GeoLean.FEM.MixedSquareReplay

open GeoLean.Wire
open GeoLean.FEM.AnisotropicSource
open GeoLean.FEM.E2ETwoCellReplay
open MeasureTheory

structure Claim where
  request : Request
  row : ReducedRow
  coordinateRadius : ℚ
  discreteOutput : ℚ
  lower : ℚ
  upper : ℚ

structure Checks (bits : Nat) (report request : Value) (packet : Packet) (claim : Claim) : Prop where
  decodedReport : decodeNumerics bits report = some (packet, claim.request, claim.row.solver)
  decodedRequest : Wire.decodeRequest bits request = some claim.request
  sameModel : packet.model = claim.request.model
  sameOutput : packet.qoi = claim.request.qoi
  requestedRadius : packet.energyRadius ≤ claim.request.energyRadius
  assembled : deriveRow packet = some claim.row
  published : checkPublished bits packet claim.row claim.coordinateRadius report = some ()
  positiveDiagonal : 0 < claim.row.diagonal
  solverValid : GeoLean.General.LinearSystem.Valid claim.row.solver 0 claim.coordinateRadius
  discreteOutput : exactDiscreteQoI packet claim.row = claim.discreteOutput
  discreteEnclosed : claim.lower ≤ claim.discreteOutput ∧ claim.discreteOutput ≤ claim.upper
  finite : FiniteValid packet
  physical : E2ETwoCellBalance.Conditions packet
  gradient : MixedSquareP1.GradientConditions packet
  sameMoment : MixedSquareP1.momentResidualSquared packet = residualSquared packet
  output : MixedSquareQoI.OutputConditions packet claim.lower claim.upper

structure RequestedBounds where
  coordinateRadius : ℚ
  discreteOutput : ℚ
  lower : ℚ
  upper : ℚ

structure Replayed where
  packet : Packet
  claim : Claim

/-- Reconstruct the selected packet and reduced row, then verify the requested
exact bounds. The request is read separately from the report's embedded copy. -/
def replay (bits : Nat) (report request : Value) (bounds : RequestedBounds) : Option Replayed := do
  let (packet, embedded, solver) ← decodeNumerics bits report
  let requested ← Wire.decodeRequest bits request
  let row ← deriveRow packet
  guard (embedded = requested ∧ solver = row.solver)
  guard (packet.model = requested.model ∧ packet.qoi = requested.qoi ∧
    packet.energyRadius ≤ requested.energyRadius)
  checkPublished bits packet row bounds.coordinateRadius report
  guard (0 < row.diagonal ∧ GeoLean.General.LinearSystem.Valid row.solver 0 bounds.coordinateRadius ∧
    exactDiscreteQoI packet row = bounds.discreteOutput ∧
    (bounds.lower ≤ bounds.discreteOutput ∧ bounds.discreteOutput ≤ bounds.upper))
  guard (FiniteValid packet ∧ E2ETwoCellBalance.Conditions packet ∧ MixedSquareP1.GradientConditions packet ∧
    MixedSquareP1.momentResidualSquared packet = residualSquared packet ∧
    MixedSquareQoI.OutputConditions packet bounds.lower bounds.upper)
  return ⟨packet, ⟨requested, row, bounds.coordinateRadius, bounds.discreteOutput, bounds.lower, bounds.upper⟩⟩

theorem replay_sound {bits report request bounds result}
    (accepted : replay bits report request bounds = some result) :
    Checks bits report request result.packet result.claim := by
  unfold replay at accepted
  obtain ⟨⟨packet, embedded, solver⟩, reportRead, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨requested, requestRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨row, assembled, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, sameRequest, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, sameProblem, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, published, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, reduced, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, continuum, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : Replayed.mk packet
      ⟨requested, row, bounds.coordinateRadius, bounds.discreteOutput, bounds.lower, bounds.upper⟩ = result :=
    Option.some.inj returned
  subst result
  have agreement : embedded = requested ∧ solver = row.solver := by simpa [guard] using sameRequest
  have problem : packet.model = requested.model ∧ packet.qoi = requested.qoi ∧
      packet.energyRadius ≤ requested.energyRadius := by simpa [guard] using sameProblem
  have algebra : 0 < row.diagonal ∧ GeoLean.General.LinearSystem.Valid row.solver 0 bounds.coordinateRadius ∧
      exactDiscreteQoI packet row = bounds.discreteOutput ∧
      (bounds.lower ≤ bounds.discreteOutput ∧ bounds.discreteOutput ≤ bounds.upper) := by simpa [guard] using reduced
  have energy : FiniteValid packet ∧ E2ETwoCellBalance.Conditions packet ∧
      MixedSquareP1.GradientConditions packet ∧ MixedSquareP1.momentResidualSquared packet = residualSquared packet ∧
      MixedSquareQoI.OutputConditions packet bounds.lower bounds.upper := by simpa [guard] using continuum
  exact ⟨by simpa only [agreement.1, agreement.2] using reportRead, requestRead, problem.1, problem.2.1, problem.2.2,
    assembled, by simpa using published, algebra.1, algebra.2.1, algebra.2.2.1, algebra.2.2.2,
    energy.1, energy.2.1, energy.2.2.1, energy.2.2.2.1, energy.2.2.2.2⟩

structure Enclosures (packet : Packet) (claim : Claim) : Prop where
  uniqueFree : ∃! u : ℚ, claim.row.diagonal * u = claim.row.rhs
  solver :
    (GeoLean.General.LinearSystem.Claim.mk claim.row.solver.approximation claim.coordinateRadius).denotation
  reducedOutput : exactDiscreteQoI packet claim.row = claim.discreteOutput ∧
    claim.lower ≤ claim.discreteOutput ∧ claim.discreteOutput ≤ claim.upper
  trial : MixedSquareP1.TrialMeaning packet
  residual : residualSquared packet ≤ claim.request.energyRadius ^ 2
  energy : MixedSquareP1.EnergyEnclosure packet
  continuumOutput : MixedSquareQoI.Enclosure packet claim.lower claim.upper

/-- The same resolved originals determine the material, boundary, weak measure and output. -/
structure ResolvedContext (packet : Packet) (claim : Claim) : Prop where
  geometry : selectedMesh packet
  mesh_exact : packet.model.mesh = claim.request.model.mesh
  material_exact : packet.model.mesh.materials = claim.request.model.mesh.materials
  boundary_exact : packet.model.mesh.boundaries = claim.request.model.mesh.boundaries
  values_exact : packet.model.dirichlet = claim.request.model.dirichlet
  cell_load : ∀ cell : Fin 2, E2ETwoCellBalance.cellLoad packet cell = claim.request.model.loads[cell.val]!
  assembled : deriveRow packet = some claim.row
  measure_exact : MixedSquareProblem.measure = volume.restrict E2ETwoCellBalance.mesh.domain
  qoi_exact : packet.qoi = claim.request.qoi

theorem Checks.resolved_context {bits report request packet claim}
    (checked : Checks bits report request packet claim) : ResolvedContext packet claim where
  geometry := checked.physical.1
  mesh_exact := congrArg Model.mesh checked.sameModel
  material_exact := congrArg (fun model : Model => model.mesh.materials) checked.sameModel
  boundary_exact := congrArg (fun model : Model => model.mesh.boundaries) checked.sameModel
  values_exact := congrArg Model.dirichlet checked.sameModel
  cell_load cell := by rw [E2ETwoCellBalance.cellLoad, checked.sameModel]
  assembled := checked.assembled
  measure_exact := by rw [MixedSquareProblem.measure, E2ETwoCellBalance.domain_eq_square]
  qoi_exact := checked.sameOutput

open E2ETwoCellBalance (mesh)
open MixedSquareProblem (Point source)

/-- The resolved field agrees with the original request on each physical cell
for the measure used in the weak equation. Shared edges are null sets. -/
theorem ResolvedContext.load_on_cell {packet claim} (resolved : ResolvedContext packet claim)
    (cell : Fin 2) :
    (source packet : Point → ℝ) =ᵐ[volume.restrict (mesh.cell cell).domain]
      fun _ => (claim.request.model.loads[cell.val]! : ℝ) := by
  have subset : (mesh.cell cell).domain ⊆ mesh.domain := by
    intro point member
    exact Set.mem_iUnion.mpr ⟨cell, member⟩
  have restricted : volume.restrict (mesh.cell cell).domain ≤ MixedSquareProblem.measure := by
    rw [resolved.measure_exact]
    exact Measure.restrict_mono subset le_rfl
  have represented : (source packet : Point → ℝ) =ᵐ[volume.restrict (mesh.cell cell).domain]
      E2ETwoCellBalance.volumeLoad packet := ae_mono restricted (MixedSquareProblem.source_ae packet)
  rw [E2ETwoCellBalance.volumeLoad] at represented
  refine represented.trans ?_
  simpa only [resolved.cell_load] using
    mesh.field_ae_cell (fun i _ => (E2ETwoCellBalance.cellLoad packet i : ℝ)) cell

theorem ResolvedContext.load_integral {packet claim} (resolved : ResolvedContext packet claim) :
    (∫ point, (source packet : Point → ℝ) point ∂MixedSquareProblem.measure) =
      ∑ cell : Fin 2, (claim.request.model.loads[cell.val]! : ℝ) / 2 := by
  have integrable (cell : Fin 2) :
      IntegrableOn (source packet : Point → ℝ) (mesh.cell cell).domain := by
    letI : IsFiniteMeasure (volume.restrict (mesh.cell cell).domain) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (mesh.cell cell).domain_compact.measure_lt_top⟩
    have constant : IntegrableOn (fun _ : Point => (claim.request.model.loads[cell.val]! : ℝ))
        (mesh.cell cell).domain := integrable_const _
    exact constant.congr (resolved.load_on_cell cell).symm
  calc
    _ = (∫ point, (source packet : Point → ℝ) point ∂volume.restrict mesh.domain) :=
      congrArg (fun μ : Measure Point => ∫ point, (source packet : Point → ℝ) point ∂μ)
        resolved.measure_exact
    _ = _ := ?_
  rw [mesh.integral_sum _ integrable]
  apply Finset.sum_congr rfl
  intro cell _
  rw [integral_congr_ae (resolved.load_on_cell cell), integral_const,
    measureReal_restrict_apply_univ, SimplexIntegration.Cell.volume, E2ETwoCellBalance.jacobian_one]
  norm_num [smul_eq_mul] <;> ring

def FromOriginal (bits : Nat) (reportBytes requestBytes : List UInt8) (claim : Claim) : Prop :=
  ∃ report request packet,
    Grammar.ByteDocument reportBytes report ∧ Grammar.ByteDocument requestBytes request ∧
      Checks bits report request packet claim ∧ Enclosures packet claim

def ResolvedFromOriginal (bits : Nat) (reportBytes requestBytes : List UInt8) (claim : Claim) : Prop :=
  ∃ report request packet,
    Grammar.ByteDocument reportBytes report ∧ Grammar.ByteDocument requestBytes request ∧
      Checks bits report request packet claim ∧ ResolvedContext packet claim ∧ Enclosures packet claim

theorem Checks.enclosures {bits report request packet claim}
    (checked : Checks bits report request packet claim) : Enclosures packet claim := by
  have energy := MixedSquareP1.energy_enclosure packet checked.physical checked.gradient
    checked.finite checked.sameMoment
  exact {
    uniqueFree := unique_free claim.row checked.positiveDiagonal
    solver := GeoLean.General.LinearSystem.claim_sound claim.row.solver 0 claim.coordinateRadius
      checked.solverValid
    reducedOutput := ⟨checked.discreteOutput, checked.discreteEnclosed⟩
    trial := MixedSquareP1.trial_meaning packet checked.gradient
    residual := (requested_residual_bound checked.finite checked.requestedRadius).2
    energy
    continuumOutput := MixedSquareQoI.continuous_qoi_enclosure packet checked.gradient checked.finite
      energy checked.output }

theorem original_enclosures {bits reportBytes requestBytes report request packet claim}
    (reportSource : Grammar.ByteDocument reportBytes report)
    (requestSource : Grammar.ByteDocument requestBytes request)
    (checked : Checks bits report request packet claim) :
    FromOriginal bits reportBytes requestBytes claim :=
  ⟨report, request, packet, reportSource, requestSource, checked, checked.enclosures⟩

theorem resolved_original_enclosures {bits reportBytes requestBytes report request packet claim}
    (reportSource : Grammar.ByteDocument reportBytes report)
    (requestSource : Grammar.ByteDocument requestBytes request)
    (checked : Checks bits report request packet claim) :
    ResolvedFromOriginal bits reportBytes requestBytes claim :=
  ⟨report, request, packet, reportSource, requestSource, checked, checked.resolved_context, checked.enclosures⟩

theorem ResolvedFromOriginal.source_enclosures {bits reportBytes requestBytes claim}
    (resolved : ResolvedFromOriginal bits reportBytes requestBytes claim) :
    FromOriginal bits reportBytes requestBytes claim := by
  obtain ⟨report, request, packet, reportSource, requestSource, checked, _, enclosed⟩ := resolved
  exact ⟨report, request, packet, reportSource, requestSource, checked, enclosed⟩

#print axioms Checks.enclosures
#print axioms Checks.resolved_context
#print axioms replay_sound
#print axioms original_enclosures
#print axioms resolved_original_enclosures
#print axioms ResolvedFromOriginal.source_enclosures

end GeoLean.FEM.MixedSquareReplay
