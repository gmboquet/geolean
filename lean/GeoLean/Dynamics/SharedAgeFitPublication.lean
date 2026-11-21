import GeoLean.Dynamics.ForcedSharedAgeSupport
import GeoLean.Dynamics.RegisteredFEMPublication
import GeoLean.Statistics.E2EObservationReplay
import GeoLean.Wire.Graph.ReferenceNodes

/-! Recompute the published shared-age inverse fit from the registered
history roster, full-enclosure checks and exact cell replays. -/
namespace GeoLean.Dynamics.SharedAgeFitPublication

open GeoLean.Wire GeoLean.Wire.Fields
open GeoLean.Wire.Graph (mapM_some_relation forall2_left forall2_right)
open GeoLean.FEM.AnisotropicSource (Packet)
open ForcedMultirateHistory (decodeOriginalHistory)
open FEMForcingTransfer (QoI Registration)
open FEMReservoirSampling (physicalOutput physicalOutput_mem)
open ForcedSharedAgeSupport
open ForcedSharedAgeSupport.FittedReadouts
open ForcedSharedAgeSupport.InversePublication (Projection supportStatus)
open Set

structure Context where
  bits : Nat
  resultBits : Nat
  protocol : Value
  alignment : Value
  base : Value
  registration : Registration
  packet : Packet
  lower : ℚ
  upper : ℚ
  groups : List Group

structure Custody where
  alignment : String
  femPacket : String
  identification : String

structure CellInput extends FitCell where
  chosenAges : List (Option ℕ)

structure HistoryInput where
  name : String
  trajectory : Value
  coarseAges : List (List ℕ)
  cells : List CellInput

private structure HistoryResult where
  name : String
  outer : List (ℚ × ℚ)
  attained : Bool

private def checkHeader (ctx : Context) (pins : Custody) (publication : Value) : Option Unit := do
  checkAlignmentRoster pins.alignment ctx.protocol
  let .object protocol := ctx.protocol | none
  let identity ← object? ["algorithm", "digest"] (← field? protocol "identity")
  literal? "scicert-canonical-json-sha256-domain" (← field? identity "algorithm")
  let .string protocolDigest ← field? identity "digest" | none
  let .object alignment := ctx.alignment | none
  let depth ← (field? alignment "continuum_dyadic_depth").bind (natural? 3)
  let .object fields := publication | none
  literal? protocolDigest (← field? fields "protocol_digest")
  literal? pins.alignment (← field? fields "alignment_sha256")
  literal? pins.femPacket (← field? fields "continuum_fem_packet_sha256")
  literal? pins.identification (← field? fields "identification_sha256")
  let publishedDepth ← (field? fields "continuum_dyadic_depth").bind (natural? 3)
  guard (publishedDepth = depth)

private def checkWitness (ctx : Context) (input : HistoryInput) (row : CellInput) : Option Unit :=
  replayCellWitness ctx.bits ctx.resultBits ctx.base input.trajectory row.trajectory ctx.registration ctx.packet
    row.interval.1 row.interval.2 (some ctx.groups) row.chosenAges

private def replayHistory (ctx : Context) (partition : List (ℚ × ℚ))
    (input : HistoryInput) : Option HistoryResult := do
  replayCandidateAges ctx.bits ctx.resultBits ctx.protocol ctx.alignment ctx.base input.trajectory input.name
    ctx.registration ctx.packet ctx.lower ctx.upper (some ctx.groups) input.coarseAges
  let fine ← replayFitCells ctx.bits ctx.resultBits ctx.alignment ctx.base input.trajectory ctx.registration
    ctx.packet ctx.lower ctx.upper (some ctx.groups) (input.cells.map CellInput.toFitCell)
  let _ ← input.cells.mapM (checkWitness ctx input)
  let coarse := fitCellSupported ctx.groups input.coarseAges
  let attained := input.cells.all (fun row => fitChoicesComplete ctx.groups row.chosenAges)
  guard (attained → coarse ∧ fine = partition)
  return ⟨input.name, if coarse then fine else [], attained⟩

private def cellIndices (partition outer : List (ℚ × ℚ)) : List ℕ :=
  partition.zipIdx.filterMap fun (cell, i) => if outer.contains cell then some i else none

private def project (partition : List (ℚ × ℚ)) (rows : List HistoryResult) : Projection :=
  let retained := (rows.filter (fun row => !row.outer.isEmpty)).map HistoryResult.name
  let witnessed := (rows.filter HistoryResult.attained).map HistoryResult.name
  let masks := rows.map fun row => (row.name, cellIndices partition row.outer)
  let cells := partition.filter fun cell => rows.any (fun row => row.outer.contains cell)
  ⟨supportStatus cells witnessed, "OUTER_ENCLOSURE", retained, witnessed, masks, cells, false⟩

/-- The fit section is checked against the same complete roster, outer cell
sets and inner witnesses. The remaining inverse sections have separate roots. -/
def replay (ctx : Context) (pins : Custody) (inputs : List HistoryInput) (publication : Value) :
    Option Projection := do
  checkHeader ctx pins publication
  let names ← registeredCandidateNames ctx.protocol
  guard (!names.isEmpty ∧ inputs.map HistoryInput.name = names)
  guard (ctx.groups.all (fun g => decide (g.partition = "fit" ∨ g.partition = "calibration" ∨
      g.partition = "confirmation")) ∧
    ctx.groups.any (fun g => g.partition == "fit" || g.partition == "calibration") ∧
    ctx.groups.any (fun g => g.partition == "confirmation"))
  let partition ← registeredDyadicCells ctx.alignment ctx.lower ctx.upper
  let rows ← inputs.mapM (replayHistory ctx partition)
  let actual ← InversePublication.decode ctx.bits names publication
  guard (actual = project partition rows)
  guard (rows.all (fun row => decide (actual.cellsFor partition row.name = some row.outer)))
  return actual

/-- Fit and its inferences refer to the same continuum FEM quantity. -/
def Fit (ctx : Context) (input : HistoryInput) : Prop :=
  OriginalFitAt ctx.bits ctx.resultBits ctx.base input.trajectory ctx.registration
    (some ctx.groups) (physicalOutput ctx.packet)

def VerifiedCells (ctx : Context) (partition : List (ℚ × ℚ)) (input : HistoryInput) : Prop :=
  input.cells.map (fun row => row.interval) = partition ∧
    ∀ row ∈ input.cells, replayCellAges ctx.bits ctx.resultBits ctx.base input.trajectory row.trajectory
      ctx.registration ctx.packet row.interval.1 row.interval.2 (some ctx.groups) row.outerAges = some ()

structure Consequences (ctx : Context) (inputs : List HistoryInput) (publication : Value)
    (result : Projection) : Prop where
  custodyDecoded : InversePublication.decode ctx.bits (inputs.map HistoryInput.name) publication = some result
  allHistories : registeredCandidateNames ctx.protocol = some (inputs.map HistoryInput.name)
  outer : ∀ input ∈ inputs, Fit ctx input →
    ∃ partition cells, registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition ∧
      result.cellsFor partition input.name = some cells ∧ input.name ∈ result.retained ∧
      ∃ cell ∈ cells, cell ∈ result.cells ∧
        physicalOutput ctx.packet ∈ Icc (cell.1 : ℝ) (cell.2 : ℝ)
  witnessed : ∀ name ∈ result.witnessed, ∃ input ∈ inputs, input.name = name ∧ Fit ctx input
  cellsChecked : ∃ partition, registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition ∧
    ∀ input ∈ inputs, VerifiedCells ctx partition input

private theorem replayHistory_sound {ctx : Context} {partition : List (ℚ × ℚ)}
    {input : HistoryInput} {row : HistoryResult}
    (grid : registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition)
    (fem : QoI ctx.packet ctx.lower ctx.upper)
    (checked : replayHistory ctx partition input = some row) :
    row.name = input.name ∧
    (∀ cell ∈ row.outer, cell ∈ partition) ∧
    (Fit ctx input → InClosedCells (physicalOutput ctx.packet) row.outer) ∧
    (row.attained = true → Fit ctx input) ∧ VerifiedCells ctx partition input := by
  unfold replayHistory at checked
  obtain ⟨_, coarseRun, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨fine, fineRun, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨choices, witnessRuns, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have returnedRow : HistoryResult.mk input.name (if fitCellSupported ctx.groups input.coarseAges
        then fine else []) (input.cells.all (fun cell => fitChoicesComplete ctx.groups cell.chosenAges)) = row :=
    Option.some.inj returned
  subst row
  obtain ⟨cellGrid, fineSubset⟩ := replayFitCells_partition fineRun
  have sameGrid := Option.some.inj (cellGrid.symm.trans grid)
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro cell inside
    have found : cell ∈ fine := by
      change cell ∈ (if fitCellSupported ctx.groups input.coarseAges then fine else []) at inside
      split at inside
      · exact inside
      · simp at inside
    rw [← sameGrid]
    exact fineSubset cell found
  · intro fit
    obtain ⟨base, original, roster, baseRead, originalRead, groupsRead, _, support⟩ :=
      replayCandidateAges_sound fem coarseRun
    have coarse := originalFit_requires_mask
      ⟨base, original, roster, baseRead, originalRead, groupsRead, support⟩ fit
    change (some (fitCellSupported ctx.groups input.coarseAges)) = some true at coarse
    change InClosedCells _ (if fitCellSupported ctx.groups input.coarseAges then fine else [])
    rw [if_pos (Option.some.inj coarse)]
    exact replayFitCells_sound fineRun (physicalOutput_mem fem) fit
  · intro attained
    have bound := (registeredDyadicCells_sound cellGrid _).mpr (physicalOutput_mem fem)
    obtain ⟨bounds, listed, enclosed⟩ := bound
    rw [List.map_map] at listed
    obtain ⟨cell, member, rfl⟩ := List.mem_map.mp listed
    obtain ⟨validated, _, evaluated⟩ := forall2_left
      (mapM_some_relation (checkWitness ctx input) witnessRuns) member
    cases validated
    have complete := List.all_eq_true.mp attained cell member
    exact fit_at_of_witness (replayCellFit_sound evaluated (congrArg some complete) _ enclosed)
  · refine ⟨?_, ?_⟩
    · simpa only [List.map_map] using sameGrid
    · intro cell member
      exact replayFitCells_checked fineRun cell.toFitCell (List.mem_map.mpr ⟨cell, member, rfl⟩)

/-- Actual fits lie in the published union, and each published witness has
an actual compatible trajectory at the same FEM quantity. -/
theorem replay_sound {ctx : Context} {pins : Custody} {inputs : List HistoryInput} {publication : Value}
    {result : Projection} (fem : QoI ctx.packet ctx.lower ctx.upper)
    (accepted : replay ctx pins inputs publication = some result) :
    Consequences ctx inputs publication result := by
  unfold replay at accepted
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨names, registeredNames, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, namesCheck, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨partition, grid, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨rows, run, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨actual, decoded, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, compared, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, masks, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have sameNames : inputs.map HistoryInput.name = names := by
    by_contra wrong
    simp [guard, wrong] at namesCheck
  have projected : actual = project partition rows := by
    by_contra wrong
    simp [guard, wrong] at compared
  have sameResult := Option.some.inj returned
  subst result
  have decodedMasks : ∀ row ∈ rows, actual.cellsFor partition row.name = some row.outer := by
    simpa [guard] using masks
  rw [projected] at decoded decodedMasks ⊢
  have paired := mapM_some_relation (replayHistory ctx partition) run
  refine ⟨by simpa only [sameNames] using decoded, by simpa only [sameNames] using registeredNames, ?_, ?_, ?_⟩
  · intro input member fit
    obtain ⟨row, listed, checked⟩ := forall2_left paired member
    obtain ⟨name, subset, outer, _⟩ := replayHistory_sound grid fem checked
    obtain ⟨cell, belongs, enclosed⟩ := outer fit
    have nonempty : row.outer.isEmpty = false := by
      cases equation : row.outer with
      | nil => simp [equation] at belongs
      | cons _ _ => rfl
    have sameCells := decodedMasks row listed
    rw [name] at sameCells
    refine ⟨partition, row.outer, grid, sameCells, ?_, cell, belongs, ?_, enclosed⟩
    · exact List.mem_map.mpr ⟨row, List.mem_filter.mpr ⟨listed, by simp [nonempty]⟩, name⟩
    refine List.mem_filter.mpr ⟨subset cell belongs, ?_⟩
    exact List.any_eq_true.mpr ⟨row, listed, List.contains_iff_mem.mpr belongs⟩
  · intro name member
    obtain ⟨row, retained, named⟩ := List.mem_map.mp member
    obtain ⟨listed, attained⟩ := List.mem_filter.mp retained
    obtain ⟨input, submitted, checked⟩ := forall2_right paired listed
    obtain ⟨eq, _, _, witness, _⟩ := replayHistory_sound grid fem checked
    exact ⟨input, submitted, eq.symm.trans named, witness attained⟩
  · refine ⟨partition, grid, ?_⟩
    intro input member
    obtain ⟨_, _, checked⟩ := forall2_left paired member
    exact (replayHistory_sound grid fem checked).2.2.2.2

/-- The checked fit section belongs to the exact submitted publication. The
formal consequences use the separately checked continuum FEM enclosure. -/
theorem original_fit_publication {bytes : List UInt8}
    {ctx : Context} {pins : Custody} {inputs : List HistoryInput} {publication : Value}
    {result : Projection} (original : Grammar.ByteDocument bytes publication)
    (fem : QoI ctx.packet ctx.lower ctx.upper)
    (accepted : replay ctx pins inputs publication = some result) :
    Grammar.ByteDocument bytes publication ∧ Consequences ctx inputs publication result :=
  ⟨original, replay_sound fem accepted⟩

/-- Reconstruct the ages and fit/confirmation split from the original
registered chronology and readout attachments. Pins are measured by the
verifier before generating the Lean proof. -/
def readOriginalGroups (bits : Nat) (protocol alignment : Value) (ids : OriginalIdentities)
    (affineBytes dates readouts : List UInt8) : Option (List Group) := do
  GeoLean.Statistics.E2EObservationReplay.checkAffineSources protocol ids.affineSource ids.readouts
    affineBytes readouts
  FEMReservoirSampling.checkRegistrationRoster ids.forcing protocol
  let chronology ← GeoLean.Statistics.E2EChronologyObservations.reconstruct protocol dates
  let observations ← GeoLean.Statistics.E2EAffineLikelihood.readAffineRoster protocol readouts
  decodeGroups bits ids chronology observations alignment

structure HistoryDocuments where
  candidate : List UInt8
  cells : List (List UInt8)

structure OriginalDocuments where
  protocol : List UInt8
  alignment : List UInt8
  numerical : List UInt8
  request : List UInt8
  registration : List UInt8
  affine : List UInt8
  baseTrajectory : List UInt8
  basePublication : List UInt8
  chronology : List UInt8
  readouts : List UInt8
  inverse : List UInt8
  histories : List HistoryDocuments

structure SourceBinding (ctx : Context) (bytes : OriginalDocuments) (ids : OriginalIdentities)
    (inputs : List HistoryInput) (numerical request registration affine basePublication inverse : Value)
    (claim : GeoLean.FEM.MixedSquareReplay.Claim) (r : RegisteredFEMPublication.Replay) : Prop where
  protocolSource : Grammar.ByteDocument bytes.protocol ctx.protocol
  alignmentSource : Grammar.ByteDocument bytes.alignment ctx.alignment
  numericalSource : Grammar.ByteDocument bytes.numerical numerical
  requestSource : Grammar.ByteDocument bytes.request request
  registrationSource : Grammar.ByteDocument bytes.registration registration
  affineSource : Grammar.ByteDocument bytes.affine affine
  baseSource : Grammar.ByteDocument bytes.baseTrajectory ctx.base
  basePublicationSource : Grammar.ByteDocument bytes.basePublication basePublication
  inverseSource : Grammar.ByteDocument bytes.inverse inverse
  histories : List.Forall₂ (fun (input : HistoryInput) (raw : HistoryDocuments) =>
    Grammar.ByteDocument raw.candidate input.trajectory ∧ List.Forall₂
      (fun (cell : CellInput) (doc : List UInt8) => Grammar.ByteDocument doc cell.trajectory)
      input.cells raw.cells) inputs bytes.histories
  originalGroups : readOriginalGroups ctx.bits ctx.protocol ctx.alignment ids bytes.affine
    bytes.chronology bytes.readouts = some ctx.groups
  fem : GeoLean.FEM.MixedSquareReplay.Checks ctx.bits numerical request ctx.packet claim
  trajectory : RegisteredFEMPublication.Checks ctx.bits ctx.resultBits ids.forcing ids.affineSource numerical
    registration affine ctx.base basePublication ctx.packet claim r
  sameRegistration : ctx.registration = r.registration
  bounds : claim.lower = ctx.lower ∧ claim.upper = ctx.upper

/-- The input-byte binding uses the same registered FEM packet and scoped
trajectory that supply the published fit's continuum quantity. -/
theorem original_registered_fit_publication {ctx : Context} {bytes : OriginalDocuments}
    {ids : OriginalIdentities} {pins : Custody} {inputs : List HistoryInput}
    {numerical request registration affine basePublication inverse : Value}
    {claim : GeoLean.FEM.MixedSquareReplay.Claim} {r : RegisteredFEMPublication.Replay}
    {result : Projection}
    (sources : SourceBinding ctx bytes ids inputs numerical request registration affine basePublication inverse claim r)
    (accepted : replay ctx pins inputs inverse = some result) :
    SourceBinding ctx bytes ids inputs numerical request registration affine basePublication inverse claim r ∧
    Consequences ctx inputs inverse result := by
  refine ⟨sources, replay_sound ?_ accepted⟩
  rw [← sources.bounds.1, ← sources.bounds.2]
  exact sources.fem.enclosures.continuumOutput

#print axioms replay_sound
#print axioms original_fit_publication
#print axioms original_registered_fit_publication

end GeoLean.Dynamics.SharedAgeFitPublication
