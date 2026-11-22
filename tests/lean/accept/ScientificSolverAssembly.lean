import GeoLean.General.ScientificSolverAssembly

namespace GeoLean.ScientificSolverAssemblyFixture
open GeoLean.General
open GeoLean.General.LinearSystem GeoLean.General.ScientificSolverAssembly
open scoped BigOperators

set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private structure Model where
  leftMaterial : ℚ
  rightMaterial : ℚ
  coupling : ℚ
  load : List ℚ
  candidate : List ℚ
  quantity : Affine
  deriving DecidableEq

private def assemble (model : Model) : Option Approximation :=
  some ⟨⟨2, [0, 2, 4], [0, 1, 0, 1],
    [model.leftMaterial + model.coupling, model.coupling, model.coupling, model.rightMaterial + model.coupling]⟩,
    model.load, model.candidate, some model.quantity⟩

private def qoi : Affine := ⟨2, [4, -3]⟩

private def approximation : Approximation :=
  ⟨⟨2, [0, 2, 4], [0, 1, 0, 1], [4, 1, 1, 3]⟩, [1, 1], [0, 0], some qoi⟩

private def selected : Selection Model where
  sources := ⟨⟨"two-coordinate-model", 19⟩, ⟨"two-coordinate-mesh", 23⟩,
    ⟨"independent-materials", 29⟩, ⟨"original-load", 31⟩, ⟨"selected-affine-quantity", 37⟩⟩
  model := ⟨3, 2, 1, [1, 1], [0, 0], qoi⟩
  request := ⟨approximation, 1⟩

private def packet := (include_str "../../fixtures/solver_replay/dominance-packet.json").toUTF8.data.toList
private def request := (include_str "../../fixtures/solver_replay/dominance-request.json").toUTF8.data.toList
private def limits : GeoLean.Wire.Limits := {bytes := 8192}
private def solverResult : SolverReplay.Result :=
  ⟨.rational ⟨approximation, .dominance 2, 2⟩, selected.request⟩

private theorem originalReplay : SolverReplay.replay packet request limits 4096 = .ok solverResult := by
  apply SolverReplay.replay_of_valid_witness (eta := 0)
  · decide +kernel
  · decide +kernel
  · rfl
  · exact True.intro
  · decide +kernel

private theorem reconstructed : assemble selected.model = some selected.request.approximation := by
  decide +kernel

theorem original_scientific_assembly_replayed :
    (replayScientific assemble selected selected packet request limits 4096).toOption.isSome = true :=
  (replayScientific_checks assemble selected selected originalReplay).mpr ⟨rfl, reconstructed, rfl⟩

private theorem checkedPresent :
    (check assemble selected selected (SolverReplay.replay_sound originalReplay)).isSome = true :=
  (check_accepts assemble selected selected (SolverReplay.replay_sound originalReplay)).mpr ⟨rfl, reconstructed, rfl⟩

private def checked : Checked assemble selected selected packet request limits 4096 solverResult :=
  (check assemble selected selected (SolverReplay.replay_sound originalReplay)).get checkedPresent

theorem original_scientific_target_proved : selected.request.denotation :=
  checked.scientific_request

private noncomputable def exactState (i : Index approximation) : ℝ :=
  if i.val = 0 then 2 / 11 else 3 / 11

private theorem stateSolves : solution selected.request.approximation exactState := by
  funext coordinate
  change (∑ j : Fin 2, (approximation.A coordinate j : ℝ) * exactState j) =
    (approximation.b coordinate : ℝ)
  rw [Fin.sum_univ_two]
  fin_cases coordinate <;>
    norm_num [exactState, approximation, Approximation.A, Approximation.b, CSR.entry, CSR.row, CSR.start,
      List.lookup, show ((1 : Nat) == 0) = false from rfl]

theorem exact_affine_target_value : affineValue qoi exactState = (21 / 11 : ℝ) := by
  change 2 + (∑ i : Fin 2, (qoi.weights[i.val]?.getD 0 : ℚ) * exactState i) = (21 / 11 : ℝ)
  rw [Fin.sum_univ_two]
  norm_num [qoi, exactState, approximation]

theorem original_scientific_algebraic_radius :
    ((checked.affineAlgebraicError exactState stateSolves qoi rfl).allowance.map Subtype.val) = some (7 : ℝ) := by
  rw [Checked.affineAlgebraicError_radius]
  have radius : solverResult.radius = 1 := by decide +kernel
  rw [radius]
  change some ((∑ i : Fin 2, |((qoi.weights[i.val]?.getD 0 : ℚ) : ℝ)|) * ((1 : ℚ) : ℝ)) = some (7 : ℝ)
  rw [Fin.sum_univ_two]
  norm_num [qoi]

private noncomputable def reported : ℝ :=
  affineValue qoi (fun i => (selected.request.approximation.v i : ℝ))

private noncomputable def reference (_ : Model) : ℝ := affineValue qoi exactState + 1 / 4

private noncomputable def difference : ErrorChannel → ℝ
  | .data => 1 / 4
  | .algebraic => affineValue qoi exactState - reported
  | .roundoff | .quadrature | .geometry | .boundary | .reconstruction => 0

private noncomputable def errors : AffineErrorModel selected reference exactState qoi where
  difference := difference
  algebraic_exact := rfl
  total_exact := by
    have roster : (Finset.univ : Finset ErrorChannel) =
      {.data, .algebraic, .roundoff, .quadrature, .geometry, .boundary, .reconstruction} := by decide +kernel
    rw [roster]
    simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
    change reference selected.model - reported = _
    simp only [difference, reference, add_zero]
    ring

private noncomputable def other : ∀ channel, channel ≠ .algebraic → SolverErrorEvidence (errors.difference channel)
  | .data, _ => .bounded (1 / 4) (by norm_num [errors, difference])
  | .algebraic, excluded => False.elim (excluded rfl)
  | .roundoff, _ => .exactZero rfl
  | .quadrature, _ => .exactZero rfl
  | .geometry, _ => .exactZero rfl
  | .boundary, _ => .exactZero rfl
  | .reconstruction, _ => .exactZero rfl

private theorem totalPresent : (checked.checkAffineErrorBudget stateSolves rfl errors other).isSome = true := by
  unfold Checked.checkAffineErrorBudget
  apply (CheckedSolverErrorBudget.check_accepts _).mpr
  intro channel
  cases channel <;> rfl

theorem original_scientific_total_error_checked :
    ∃ budget, checked.checkAffineErrorBudget stateSolves rfl errors other = some budget ∧
      |reference selected.model - reported| ≤ budget.totalRadius := by
  have present := totalPresent
  cases computed : checked.checkAffineErrorBudget stateSolves rfl errors other with
  | none => simp [computed] at present
  | some budget => exact ⟨budget, rfl, errors.total_enclosure budget⟩

private theorem refusesScope {source demand : List UInt8} {result : SolverReplay.Result}
    (solved : SolverReplay.replay source demand limits 4096 = .ok result)
    (expected submitted : Selection Model)
    (mismatch : ¬ (submitted = expected ∧ assemble expected.model = some expected.request.approximation ∧
      result.requested = expected.request)) :
    (replayScientific assemble expected submitted source demand limits 4096).toOption.isSome = false := by
  cases present : (replayScientific assemble expected submitted source demand limits 4096).toOption.isSome
  · rfl
  · exact False.elim (mismatch ((replayScientific_checks assemble expected submitted solved).mp present))

theorem changed_material_source_refused :
    let submitted := {selected with sources := {selected.sources with material := ⟨"foreign-materials", 29⟩}}
    (replayScientific assemble selected submitted packet request limits 4096).toOption.isSome = false :=
  refusesScope originalReplay selected _ (by decide +kernel)

theorem changed_model_source_refused :
    let submitted := {selected with sources := {selected.sources with model := ⟨"foreign-model", 19⟩}}
    (replayScientific assemble selected submitted packet request limits 4096).toOption.isSome = false :=
  refusesScope originalReplay selected _ (by decide +kernel)

theorem changed_assembled_operator_refused :
    let changed := {selected with model := {selected.model with leftMaterial := 4}}
    (replayScientific assemble changed changed packet request limits 4096).toOption.isSome = false :=
  refusesScope originalReplay _ _ (by decide +kernel)

theorem changed_assembled_load_refused :
    let changed := {selected with model := {selected.model with load := [1, 2]}}
    (replayScientific assemble changed changed packet request limits 4096).toOption.isSome = false :=
  refusesScope originalReplay _ _ (by decide +kernel)

theorem changed_assembled_quantity_refused :
    let changed := {selected with model := {selected.model with quantity := ⟨2, [4, 3]⟩}}
    (replayScientific assemble changed changed packet request limits 4096).toOption.isSome = false :=
  refusesScope originalReplay _ _ (by decide +kernel)

private def alternatePacket :=
  (include_str "../../fixtures/solver_replay/approximate-inverse-packet.json").toUTF8.data.toList
private def alternateRequest :=
  (include_str "../../fixtures/solver_replay/approximate-inverse-request.json").toUTF8.data.toList

private def alternateResult : SolverReplay.Result :=
  let other : Approximation := {approximation with operator := {approximation.operator with values := [1, 2, 3, 4]}}
  let inverse : CSR := ⟨2, [0, 2, 4], [0, 1, 0, 1], [-9 / 5, 9 / 10, 27 / 20, -9 / 20]⟩
  ⟨.rational ⟨other, .approximate inverse (1 / 10), 2⟩, ⟨other, 1⟩⟩

private theorem alternateValid :
    SolverReplay.replay alternatePacket alternateRequest limits 4096 = .ok alternateResult := by
  apply SolverReplay.replay_of_valid_witness (eta := 9 / 10)
  · decide +kernel
  · decide +kernel
  · rfl
  · exact True.intro
  · decide +kernel

theorem independently_valid_foreign_solver_refused :
    (replayScientific assemble selected selected alternatePacket alternateRequest limits 4096).toOption.isSome =
      false :=
  refusesScope alternateValid selected selected (by decide +kernel)

private noncomputable def unresolvedGeometry
    (channel : ErrorChannel) (nonalgebraic : channel ≠ .algebraic) :
    SolverErrorEvidence (errors.difference channel) :=
  if channel = .geometry then .unresolved else other channel nonalgebraic

theorem unresolved_geometry_prevents_scientific_total :
    (checked.checkAffineErrorBudget stateSolves rfl errors unresolvedGeometry).isSome = false :=
  checked.checkAffineErrorBudget_refuses_unresolved stateSolves rfl errors unresolvedGeometry .geometry
    (by decide) (by simp [unresolvedGeometry])

#print axioms original_scientific_assembly_replayed
#print axioms original_scientific_target_proved
#print axioms exact_affine_target_value
#print axioms original_scientific_algebraic_radius
#print axioms original_scientific_total_error_checked
#print axioms changed_material_source_refused
#print axioms changed_model_source_refused
#print axioms changed_assembled_operator_refused
#print axioms changed_assembled_load_refused
#print axioms changed_assembled_quantity_refused
#print axioms independently_valid_foreign_solver_refused
#print axioms unresolved_geometry_prevents_scientific_total

end GeoLean.ScientificSolverAssemblyFixture
