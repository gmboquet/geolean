import GeoLean.Dynamics.SharedAgeFitPublication

/-! Verify the signed first-minus-second BP age differences and coherent
ordering witnesses in the original inverse publication. -/
namespace GeoLean.Dynamics.SharedAgeDifferencePublication

open Set GeoLean.Wire
open GeoLean.Wire.Graph (mapM_some_relation forall2_left forall2_right)
open FEMForcingTransfer (QoI)
open FEMReservoirSampling (physicalOutput physicalOutput_mem)
open ForcedMultirateHistory (decodeOriginalHistory)
open ForcedSharedAgeSupport
open ForcedSharedAgeSupport.FittedReadouts
open ForcedSharedAgeSupport.AgeDifferencePublication (CellBound Witness Pair Projection orderingOf orderCovers
  fittedCellKeys)
open SharedAgeFitPublication (Context Custody Fit HistoryInput VerifiedCells)

def pairIndices (axes : List (ℕ × String × String)) (pair : Pair) : Option (ℕ × ℕ) := do
  let first ← axes.find? (fun axis => axis.2.1 == pair.first)
  let second ← axes.find? (fun axis => axis.2.1 == pair.second)
  return (first.1, second.1)

private def endpoints (ages : List ℕ) : Option (ℕ × ℕ) := do
  return (← ages.min?, ← ages.max?)

private def checkCell (input : HistoryInput) (indices : ℕ × ℕ) (intervals : List (Int × Int))
    (bound : CellBound) : Option Unit := do
  let row ← input.cells[bound.index]?
  let first ← row.outerAges[indices.1]?
  let second ← row.outerAges[indices.2]?
  guard (endpoints first = some bound.firstAge ∧ endpoints second = some bound.secondAge)
  guard (bound.difference = ((bound.firstAge.1 : Int) - (bound.secondAge.2 : Int),
      (bound.firstAge.2 : Int) - (bound.secondAge.1 : Int)) ∧
    intervals.any (fun interval => decide (interval.1 ≤ bound.difference.1 ∧
      bound.difference.2 ≤ interval.2)) = true)

private def checkWitness (ctx : Context) (inputs : List HistoryInput) (indices : ℕ × ℕ)
    (witness : Witness) : Option Unit := do
  let input ← inputs.find? (fun row => row.name == witness.history)
  let cell ← input.cells[witness.index]?
  guard (fitChoicesComplete ctx.groups witness.choices = true ∧
    chosenAgeDifference witness.choices indices.1 indices.2 = some witness.difference ∧
    witness.ordering = orderingOf witness.difference)
  replayCellWitness ctx.bits ctx.resultBits ctx.base input.trajectory cell.trajectory ctx.registration ctx.packet
    cell.interval.1 cell.interval.2 (some ctx.groups) witness.choices

private def checkPair (ctx : Context) (inputs : List HistoryInput) (cellCount : ℕ)
    (fit : InversePublication.Projection) (axes : List (ℕ × String × String)) (pair : Pair) : Option Unit := do
  let indices ← pairIndices axes pair
  guard (pair.cells.map (fun row => (row.history, row.index)) = fittedCellKeys fit.masks ∧
    pair.witnessedAtFEM.all (orderCovers cellCount pair.witnesses) = true)
  let _ ← pair.cells.mapM fun bound => inputs.mapM fun input =>
    if input.name = bound.history then checkCell input indices pair.intervals bound else some ()
  let _ ← pair.witnesses.mapM (checkWitness ctx inputs indices)
  return ()

/-- Check the signed differences and witnesses using an existing fit projection. -/
def replayFromFit (ctx : Context) (inputs : List HistoryInput) (fit : InversePublication.Projection)
    (publication : Value) : Option Projection := do
  let partition ← registeredDyadicCells ctx.alignment ctx.lower ctx.upper
  let axes ← fittedAgeDifferenceAxes ctx.alignment (some ctx.groups)
  let report ← AgeDifferencePublication.decode ctx.groups.length partition.length axes fit.masks publication
  let _ ← report.pairs.mapM (checkPair ctx inputs partition.length fit axes)
  return report

def replay (ctx : Context) (pins : Custody) (inputs : List HistoryInput) (publication : Value) : Option Projection := do
  let fit ← SharedAgeFitPublication.replay ctx pins inputs publication
  replayFromFit ctx inputs fit publication

def DifferenceAt (ctx : Context) (input : HistoryInput) (q : ℝ) (indices : ℕ × ℕ)
    (bound : CellBound) (intervals : List (Int × Int)) : Prop :=
  ∃ base candidate, decodeOriginalHistory ctx.bits ctx.resultBits ctx.base = some base ∧
    decodeOriginalHistory ctx.bits ctx.resultBits input.trajectory = some candidate ∧
    AgeDifferenceAt ctx.registration base candidate q ctx.groups indices.1 indices.2
      bound.difference.1 bound.difference.2 intervals

def WitnessOnCell (ctx : Context) (inputs : List HistoryInput) (partition : List (ℚ × ℚ))
    (indices : ℕ × ℕ) (witness : Witness) : Prop :=
  ∃ input ∈ inputs, input.name = witness.history ∧ witness.ordering = orderingOf witness.difference ∧
    ∃ cell, partition[witness.index]? = some cell ∧
      ∀ q ∈ Icc (cell.1 : ℝ) (cell.2 : ℝ),
        OriginalAgeDifferenceWitness ctx.bits ctx.resultBits ctx.base input.trajectory ctx.registration
          (some ctx.groups) q witness.choices indices.1 indices.2 witness.difference

structure PairFor (ctx : Context) (inputs : List HistoryInput) (partition : List (ℚ × ℚ))
    (indices : ℕ × ℕ) (pair : Pair) : Prop where
  outer : ∀ input ∈ inputs, Fit ctx input →
    ∃ bound ∈ pair.cells, bound.history = input.name ∧
      ∃ cell, partition[bound.index]? = some cell ∧ physicalOutput ctx.packet ∈ Icc (cell.1 : ℝ) (cell.2 : ℝ) ∧
        DifferenceAt ctx input (physicalOutput ctx.packet) indices bound pair.intervals
  witnesses : ∀ witness ∈ pair.witnesses, WitnessOnCell ctx inputs partition indices witness
  witnessedAtFEM : ∀ order ∈ pair.witnessedAtFEM,
    ∃ witness ∈ pair.witnesses, witness.ordering = order ∧
      ∃ input ∈ inputs, input.name = witness.history ∧ witness.ordering = orderingOf witness.difference ∧
        OriginalAgeDifferenceWitness ctx.bits ctx.resultBits ctx.base input.trajectory ctx.registration
          (some ctx.groups) (physicalOutput ctx.packet) witness.choices indices.1 indices.2 witness.difference

def Consequences (ctx : Context) (inputs : List HistoryInput) (publication : Value) (report : Projection) : Prop :=
  ∃ fit partition axes, SharedAgeFitPublication.Consequences ctx inputs publication fit ∧
    registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition ∧
    fittedAgeDifferenceAxes ctx.alignment (some ctx.groups) = some axes ∧
    AgeDifferencePublication.decode ctx.groups.length partition.length axes fit.masks publication = some report ∧
    ∀ pair ∈ report.pairs, ∃ indices, pairIndices axes pair = some indices ∧ PairFor ctx inputs partition indices pair

private theorem endpoints_sound {ages : List ℕ} {band : ℕ × ℕ} (checked : endpoints ages = some band) :
    ages.all (fun n => decide (band.1 ≤ n ∧ n ≤ band.2)) = true := by
  unfold endpoints at checked
  obtain ⟨lo, minimum, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨hi, maximum, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : (lo, hi) = band := Option.some.inj returned
  subst band
  apply List.all_eq_true.mpr
  intro age member
  apply decide_eq_true
  constructor
  · have bound := List.min?_getD_le_of_mem (k := 0) member
    simpa only [minimum, Option.getD_some] using bound
  · have bound := List.le_max?_getD_of_mem (k := 0) member
    simpa only [maximum, Option.getD_some] using bound

private theorem cell_sound {ctx : Context} {partition : List (ℚ × ℚ)} {input : HistoryInput}
    {indices : ℕ × ℕ} {intervals : List (Int × Int)} {bound : CellBound} {cell : ℚ × ℚ} {q : ℝ}
    (verified : VerifiedCells ctx partition input)
    (selected : partition[bound.index]? = some cell) (enclosed : q ∈ Icc (cell.1 : ℝ) (cell.2 : ℝ))
    (checked : checkCell input indices intervals bound = some ()) :
    DifferenceAt ctx input q indices bound intervals := by
  unfold checkCell at checked
  obtain ⟨row, present, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨first, firstAt, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨second, secondAt, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, ages, bounds⟩ := Option.bind_eq_some_iff.mp remaining
  have endpointsMatch : endpoints first = some bound.firstAge ∧ endpoints second = some bound.secondAge := by
    simpa [guard] using ages
  have arithmetic : bound.difference =
      ((bound.firstAge.1 : Int) - (bound.secondAge.2 : Int), (bound.firstAge.2 : Int) - (bound.secondAge.1 : Int)) ∧
      intervals.any (fun interval => decide (interval.1 ≤ bound.difference.1 ∧
        bound.difference.2 ≤ interval.2)) = true := by
    simpa [guard] using bounds
  have interval : row.interval = cell := by
    rw [← verified.1, List.getElem?_map, present] at selected
    exact Option.some.inj selected
  have cellFits : q ∈ Icc (row.interval.1 : ℝ) (row.interval.2 : ℝ) := by
    simpa only [interval] using enclosed
  obtain ⟨base, candidate, roster, baseRead, candidateRead, rosterRead, sound⟩ :=
    replayCellAges_sound (verified.2 row (List.mem_of_getElem? present))
  have same := Option.some.inj rosterRead
  subst roster
  exact ⟨base, candidate, baseRead, candidateRead,
    ageDifference_at_of_support (sound q cellFits) firstAt secondAt
      (endpoints_sound endpointsMatch.1) (endpoints_sound endpointsMatch.2)
      ⟨congrArg Prod.fst arithmetic.1, congrArg Prod.snd arithmetic.1⟩ arithmetic.2⟩

private theorem witness_sound {ctx : Context} {partition : List (ℚ × ℚ)} {inputs : List HistoryInput}
    {indices : ℕ × ℕ} {witness : Witness}
    (verified : ∀ input ∈ inputs, VerifiedCells ctx partition input)
    (checked : checkWitness ctx inputs indices witness = some ()) :
    WitnessOnCell ctx inputs partition indices witness := by
  unfold checkWitness at checked
  obtain ⟨input, found, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨row, present, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, validated, replayed⟩ := Option.bind_eq_some_iff.mp remaining
  have verifiedChoices : fitChoicesComplete ctx.groups witness.choices = true ∧
      chosenAgeDifference witness.choices indices.1 indices.2 = some witness.difference ∧
      witness.ordering = orderingOf witness.difference := by
    simpa [guard] using validated
  have member := List.mem_of_find?_eq_some found
  have named : input.name = witness.history := by
    have compared : (input.name == witness.history) = true :=
      List.find?_some (p := fun row : HistoryInput => row.name == witness.history) found
    exact beq_iff_eq.mp compared
  have registered := (verified input member).1
  refine ⟨input, member, named, verifiedChoices.2.2, row.interval, ?_, ?_⟩
  · simp [← registered, present]
  · intro q cell
    exact ageDifferenceWitness_at (replayCellWitness_sound replayed)
      (congrArg some verifiedChoices.1) verifiedChoices.2.1 cell

private theorem lookup_member {rows : List (String × α)} {name : String} {value : α}
    (found : rows.lookup name = some value) : (name, value) ∈ rows := by
  induction rows with
  | nil => contradiction
  | cons entry rest ih =>
    obtain ⟨key, original⟩ := entry
    by_cases same : name = key
    · subst key
      have equals : original = value := Option.some.inj (by simpa [List.lookup_cons] using found)
      simp [equals]
    · exact List.mem_cons_of_mem _ (ih (by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same] using found))

private theorem reportedCell {fit : InversePublication.Projection} {partition cells : List (ℚ × ℚ)}
    {pair : Pair} {name : String} {cell : ℚ × ℚ}
    (shape : pair.cells.map (fun row => (row.history, row.index)) = fittedCellKeys fit.masks)
    (selected : fit.cellsFor partition name = some cells) (member : cell ∈ cells) :
    ∃ bound ∈ pair.cells, bound.history = name ∧ partition[bound.index]? = some cell := by
  unfold InversePublication.Projection.cellsFor at selected
  obtain ⟨indices, found, ran⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨index, listed, hit⟩ :=
    forall2_right (mapM_some_relation (fun i => partition[i]?) ran) member
  have label : (name, index) ∈ fittedCellKeys fit.masks :=
    List.mem_flatMap.mpr ⟨(name, indices), lookup_member found, List.mem_map.mpr ⟨index, listed, rfl⟩⟩
  rw [← shape] at label
  obtain ⟨bound, published, exactKey⟩ := List.mem_map.mp label
  refine ⟨bound, published, congrArg Prod.fst exactKey, ?_⟩
  have sameIndex : bound.index = index := congrArg Prod.snd exactKey
  rwa [sameIndex]

private theorem pair_sound {ctx : Context} {inputs : List HistoryInput} {partition : List (ℚ × ℚ)}
    {fit : InversePublication.Projection} {axes : List (ℕ × String × String)} {pair : Pair} {publication : Value}
    (fem : QoI ctx.packet ctx.lower ctx.upper)
    (grid : registeredDyadicCells ctx.alignment ctx.lower ctx.upper = some partition)
    (fitted : SharedAgeFitPublication.Consequences ctx inputs publication fit)
    (checked : checkPair ctx inputs partition.length fit axes pair = some ()) :
    ∃ indices, pairIndices axes pair = some indices ∧ PairFor ctx inputs partition indices pair := by
  unfold checkPair at checked
  obtain ⟨indices, axesRead, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, shape, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨rows, boundRuns, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨witnessRows, witnessRuns, _⟩ := Option.bind_eq_some_iff.mp remaining
  have covered : pair.cells.map (fun row => (row.history, row.index)) = fittedCellKeys fit.masks ∧
      pair.witnessedAtFEM.all (orderCovers partition.length pair.witnesses) = true := by simpa [guard] using shape
  obtain ⟨originalGrid, originalGridRead, cellsChecked⟩ := fitted.cellsChecked
  have sameGrid := Option.some.inj (originalGridRead.symm.trans grid)
  subst originalGrid
  have witnesses (witness : Witness) (member : witness ∈ pair.witnesses) :
      WitnessOnCell ctx inputs partition indices witness := by
    obtain ⟨done, _, ran⟩ := forall2_left (mapM_some_relation (checkWitness ctx inputs indices) witnessRuns) member
    cases done
    exact witness_sound cellsChecked ran
  refine ⟨indices, axesRead, ⟨?_, witnesses, ?_⟩⟩
  · intro input member fits
    obtain ⟨fitGrid, cells, gridRead, selected, _, cell, listed, _, contained⟩ := fitted.outer input member fits
    have preciseGrid := Option.some.inj (gridRead.symm.trans grid)
    subst fitGrid
    obtain ⟨bound, inReport, named, atIndex⟩ := reportedCell covered.1 selected listed
    obtain ⟨checks, _, found⟩ := forall2_left (mapM_some_relation _ boundRuns) inReport
    obtain ⟨done, _, result⟩ := forall2_left (mapM_some_relation _ found) member
    cases done
    have accepted : checkCell input indices pair.intervals bound = some () := by
      simpa [named] using result
    exact ⟨bound, inReport, named, cell, atIndex, contained, cell_sound (cellsChecked input member) atIndex contained accepted⟩
  · intro order member
    obtain ⟨cell, listed, enclosed⟩ := (registeredDyadicCells_sound grid _).mpr (physicalOutput_mem fem)
    obtain ⟨index, within, atIndex⟩ := List.mem_iff_getElem.mp listed
    have indexAt : partition[index]? = some cell := List.getElem?_eq_some_iff.mpr ⟨within, atIndex⟩
    have allCells := List.all_eq_true.mp covered.2 order member
    have oneCell := List.all_eq_true.mp allCells index (List.mem_range.mpr within)
    obtain ⟨witness, inReport, matchesOrder⟩ := List.any_eq_true.mp oneCell
    have equalities : witness.index = index ∧ witness.ordering = order := by
      simpa only [Bool.and_eq_true, beq_iff_eq] using matchesOrder
    obtain ⟨input, active, named, sign, witnessedCell, witnessedAt, original⟩ := witnesses witness inReport
    rw [equalities.1] at witnessedAt
    have same := Option.some.inj (witnessedAt.symm.trans indexAt)
    subst witnessedCell
    exact ⟨witness, inReport, equalities.2, input, active, named, sign, original _ enclosed⟩

theorem replayFromFit_sound {ctx : Context} {inputs : List HistoryInput} {publication : Value}
    {fit : InversePublication.Projection} {report : Projection} (fem : QoI ctx.packet ctx.lower ctx.upper)
    (fitted : SharedAgeFitPublication.Consequences ctx inputs publication fit)
    (accepted : replayFromFit ctx inputs fit publication = some report) :
    Consequences ctx inputs publication report := by
  unfold replayFromFit at accepted
  obtain ⟨partition, grid, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨axes, axesRead, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨actual, decoded, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, verified, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : actual = report := Option.some.inj returned
  subst report
  refine ⟨fit, partition, axes, fitted, grid, axesRead, decoded, ?_⟩
  intro pair member
  obtain ⟨done, _, checked⟩ := forall2_left (mapM_some_relation _ verified) member
  cases done
  exact pair_sound fem grid fitted checked

theorem replay_sound {ctx : Context} {pins : Custody} {inputs : List HistoryInput} {publication : Value}
    {report : Projection} (fem : QoI ctx.packet ctx.lower ctx.upper)
    (accepted : replay ctx pins inputs publication = some report) :
    Consequences ctx inputs publication report := by
  obtain ⟨_, fitRun, checked⟩ := Option.bind_eq_some_iff.mp accepted
  exact replayFromFit_sound fem (SharedAgeFitPublication.replay_sound fem fitRun) checked

theorem original_registered_differences {ctx : Context} {bytes : SharedAgeFitPublication.OriginalDocuments}
    {ids : OriginalIdentities} {pins : Custody} {inputs : List HistoryInput}
    {numerical request registration affine basePublication inverse : Value}
    {claim : GeoLean.FEM.MixedSquareReplay.Claim} {r : RegisteredFEMPublication.Replay} {report : Projection}
    (sources : SharedAgeFitPublication.SourceBinding ctx bytes ids inputs numerical request registration
      affine basePublication inverse claim r) (accepted : replay ctx pins inputs inverse = some report) :
    Grammar.ByteDocument bytes.inverse inverse ∧ Consequences ctx inputs inverse report := by
  refine ⟨sources.inverseSource, replay_sound ?_ accepted⟩
  rw [← sources.bounds.1, ← sources.bounds.2]
  exact sources.fem.enclosures.continuumOutput

#print axioms replay_sound
#print axioms original_registered_differences

end GeoLean.Dynamics.SharedAgeDifferencePublication
