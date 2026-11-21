import GeoLean.Dynamics.SharedAgePosteriorPublication

/-! Check the fitted age-order and lag-window publication with the original
age axes and the fitted history weights on every registered continuum cell. -/
namespace GeoLean.Dynamics.SharedAgeOrderingPublication

open Set GeoLean.Wire
open GeoLean.Wire.Graph (Aligned mapM_some_relation forall2_left)
open GeoLean.Statistics
open GeoLean.Statistics.FiniteFittedLikelihood
  (ageOrder ageLagWindow envelope envelope_contains posterior_enclosed conditionedMixtureWeightBand
    conditionedMixtureWeight conditionedMixtureWeight_enclosed complementWeightBand)
open GeoLean.UQ.AffinePolygonMoments (Band)
open GeoLean.UQ.CalibratedPosteriorBounds
open FEMForcingTransfer (QoI)
open FEMReservoirSampling (physicalOutput mixtureBand mixture_enclosed)
open ForcedSharedAgeSupport
open ForcedSharedAgeSupport.FittedReadouts
  (OriginalAgeOrderBand OriginalOrdering replayAgeOrder replayAgeOrder_sound originalPair_with_ordering)
open ForcedSharedAgeSupport.InversePublication (PosteriorCustody)
open ForcedSharedAgeSupport.AgeOrderingPublication (Cell Event Conditioned Projection)
open SharedAgeFitPublication (Context HistoryInput)
open SharedAgePosteriorPublication

def selectOrder : String → Option (Nat × Nat → Bool)
  | "FIRST_YOUNGER" => some (ageOrder .lt)
  | "SAME_AGE" => some (ageOrder .eq)
  | "FIRST_OLDER" => some (ageOrder .gt)
  | _ => none

private def orderBand (ctx : Context) (history : HistoryInput) (cell : CellReadouts)
    (inner : List (List ℕ)) (groups : ℕ × ℕ) (keep : Nat × Nat → Bool) : Option Band := do
  let row ← history.cells[cell.index]?
  guard (row.interval = cell.interval)
  -- The publication indexes the full roster, while these witnesses cover only fitted groups.
  let left ← inner[(FittedReadouts.fitGroups (ctx.groups.take groups.1)).length]?
  let right ← inner[(FittedReadouts.fitGroups (ctx.groups.take groups.2)).length]?
  replayAgeOrder ctx.bits ctx.resultBits ctx.base history.trajectory row.trajectory ctx.registration ctx.packet
    cell.interval.1 cell.interval.2 (some ctx.groups) groups.1 groups.2 left right keep

private def mixOnCell (histories : Histories) (counts : Counts) (result : Replayed)
    (cell : CellReadouts) (first second : Band) : Option (Option Band) := do
  if 0 < (cellNormalizer histories counts result.prior cell).1 then
    let weights := cellProbability histories counts result.prior histories.first.name cell
    guard (0 ≤ weights.1 ∧ weights.2 ≤ 1)
    return some (mixtureBand weights first second)
  else
    return none

private def replayCell (ctx : Context) (histories : Histories) (counts : Counts)
    (ages : List InnerAges) (result : Replayed) (groups : ℕ × ℕ) (keep : Nat × Nat → Bool)
    (cell : CellReadouts) : Option Cell := do
  let inner ← ages[cell.index]?
  let first ← orderBand ctx histories.first cell inner.first groups keep
  let second ← orderBand ctx histories.second cell inner.second groups keep
  let probability ← mixOnCell histories counts result cell first second
  return ⟨cell.interval, [(histories.first.name, first), (histories.second.name, second)], probability⟩

private def optionalHull (bands : List (Option Band)) : Option Band := do
  let first :: rest ← bands.mapM id | none
  return envelope first rest

private def replayEvent (ctx : Context) (histories : Histories) (counts : Counts)
    (ages : List InnerAges) (result : Replayed) (groups : ℕ × ℕ) (keep : Nat × Nat → Bool) :
    Option Event := do
  let cells ← result.cells.mapM (replayCell ctx histories counts ages result groups keep)
  return ⟨cells, if result.posterior.status = "BOUNDED" then optionalHull (cells.map Cell.probability) else none⟩

private def replayConditionedCell (histories : Histories) (counts : Counts) (result : Replayed)
    (rows : CellReadouts × Cell) : Option (Band × Option (List (String × Band))) := do
  let (cell, order) := rows
  if order.probability.any (fun band => decide (0 < band.1)) then
    let first ← order.byHistory.lookup histories.first.name
    let second ← order.byHistory.lookup histories.second.name
    guard (0 ≤ first.1 ∧ 0 ≤ second.1)
    let prior := cellProbability histories counts result.prior histories.first.name cell
    let updated := conditionedMixtureWeightBand prior first second
    return (order.qoi, some [(histories.first.name, updated), (histories.second.name, complementWeightBand updated)])
  else
    return (order.qoi, none)

private def conditionedBands (cells : List (Band × Option (List (String × Band)))) (name : String) :
    List (Option Band) :=
  cells.map (fun entry => entry.2.bind (fun row => row.lookup name))

private def replayConditioned (histories : Histories) (counts : Counts) (result : Replayed)
    (event : Event) : Option Conditioned := do
  guard (result.cells.length = event.cells.length)
  let cells ← (result.cells.zip event.cells).mapM (replayConditionedCell histories counts result)
  if result.posterior.status = "BOUNDED" ∧ event.probability.any (fun band => decide (0 < band.1)) = true then
    let first ← optionalHull (conditionedBands cells histories.first.name)
    let second ← optionalHull (conditionedBands cells histories.second.name)
    return ⟨cells, some [(histories.first.name, first), (histories.second.name, second)]⟩
  else
    return ⟨cells, none⟩

private def checkOrder (ctx : Context) (histories : Histories) (counts : Counts)
    (ages : List InnerAges) (result : Replayed) (indices : ℕ × ℕ) (order : String × Event) : Bool :=
  (selectOrder order.1).any fun keep =>
    decide (replayEvent ctx histories counts ages result indices keep = some order.2)

private def checkWindow (ctx : Context) (histories : Histories) (counts : Counts)
    (ages : List InnerAges) (result : Replayed) (window : AgeOrderingPublication.Window) : Bool :=
  let (first, second, lower, upper) := window.registration
  decide (replayEvent ctx histories counts ages result (first, second) (ageLagWindow lower upper) = some window.event ∧
    replayConditioned histories counts result window.event = some window.historyGiven)

/-- Replay the complete ordering section against the previously checked fit
weights, including all declared lag windows and their posterior updates. -/
def replayFromPosterior (ctx : Context) (pins : PosteriorCustody) (histories : Histories) (counts : Counts)
    (ages : List InnerAges) (result : Replayed) (publication : Value) : Option Projection := do
  let axes ← fittedAgeDifferenceAxes ctx.alignment (some ctx.groups)
  let projection ← AgeOrderingPublication.decode histories.names axes (result.cells.map CellReadouts.interval)
    (result.cells.map (cellNormalizer histories counts result.prior))
    (registeredAgeLagWindows ctx.alignment (some ctx.groups)) pins result.posterior publication
  guard (projection.pairs.all (fun pair =>
    pair.orderings.all (checkOrder ctx histories counts ages result pair.groupIndices)) ∧
    projection.windows.all (checkWindow ctx histories counts ages result))
  return projection

def replay (ctx : Context) (pins : PosteriorCustody) (histories : Histories) (counts : Counts)
    (ages : List InnerAges) (publication : Value) : Option Projection := do
  let result ← replayWithCells ctx pins histories counts ages publication
  replayFromPosterior ctx pins histories counts ages result publication

noncomputable def firstWeight (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (readouts : String → ℝ) : ℝ :=
  (weight prior histories.first.name : ℝ) * fittedMass counts readouts histories.first.name /
    normalizer histories counts prior readouts

noncomputable def mixture (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (readouts : String → ℝ) (first second : ℝ) : ℝ :=
  let w := firstWeight histories counts prior readouts
  w * first + (1 - w) * second

private theorem orderBand_sound {ctx : Context} {history : HistoryInput} {cell : CellReadouts}
    {inner : List (List ℕ)} {groups : ℕ × ℕ} {keep : Nat × Nat → Bool} {band : Band}
    (checked : orderBand ctx history cell inner groups keep = some band) :
    OriginalAgeOrderBand ctx.bits ctx.resultBits ctx.base history.trajectory ctx.registration
      cell.interval.1 cell.interval.2 (some ctx.groups) groups.1 groups.2 keep band := by
  unfold orderBand at checked
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, _, ran⟩ := Option.bind_eq_some_iff.mp remaining
  exact replayAgeOrder_sound ran

private theorem mixOnCell_sound {histories : Histories} {counts : Counts} {result : Replayed}
    {cell : CellReadouts} {first second band : Band} {readouts : String → ℝ} {a b : ℝ}
    (checked : mixOnCell histories counts result cell first second = some (some band))
    (weights : ∀ name ∈ histories.names, 0 ≤ weight result.prior name)
    (masses : ∀ name ∈ histories.names,
      MassBound (fittedBand histories counts cell name) (fittedMass counts readouts name))
    (left : Contains first a) (right : Contains second b) :
    0 < normalizer histories counts result.prior readouts ∧
    Contains band (mixture histories counts result.prior readouts a b) ∧
    let w := cellProbability histories counts result.prior histories.first.name cell
    (0 ≤ w.1 ∧ w.2 ≤ 1) ∧ Contains w (firstWeight histories counts result.prior readouts) := by
  unfold mixOnCell at checked
  split at checked
  next positive =>
    obtain ⟨_, valid, returned⟩ := Option.bind_eq_some_iff.mp checked
    have unit : 0 ≤ (cellProbability histories counts result.prior histories.first.name cell).1 ∧
        (cellProbability histories counts result.prior histories.first.name cell).2 ≤ 1 := by
      simpa [guard] using valid
    have eq := Option.some.inj (Option.some.inj returned)
    have bound := posterior_enclosed weights masses positive (selected := histories.first.name)
      (by simp [Histories.names])
    refine ⟨(weighted_mass_enclosed _ _ _ _ weights masses).positive_of_lower positive, ?_, unit, bound⟩
    rw [← eq]
    exact mixture_enclosed unit.1 unit.2 bound left right
  next _ => simp at checked

private theorem optionalHull_contains {bands : List (Option Band)} {piece aggregate : Band} {value : ℝ}
    (computed : optionalHull bands = some aggregate) (member : some piece ∈ bands)
    (within : Contains piece value) : Contains aggregate value := by
  unfold optionalHull at computed
  obtain ⟨all, checked, returned⟩ := Option.bind_eq_some_iff.mp computed
  cases all with
  | nil => contradiction
  | cons first rest =>
    obtain ⟨found, listed, eq⟩ := forall2_left (mapM_some_relation id checked) member
    have same : piece = found := Option.some.inj eq
    have overall : envelope first rest = aggregate := Option.some.inj returned
    rw [← overall]
    exact envelope_contains listed (same ▸ within)

private theorem optionalHull_member {bands : List (Option Band)} {piece : Option Band} {aggregate : Band}
    (computed : optionalHull bands = some aggregate) (member : piece ∈ bands) :
    ∃ band, piece = some band := by
  unfold optionalHull at computed
  obtain ⟨_, checked, _⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨band, _, recorded⟩ := forall2_left (mapM_some_relation id checked) member
  exact ⟨band, recorded⟩

private theorem zipped_member {f : α → β → Prop} {xs : List α} {ys : List β} {x : α}
    (matched : Aligned f xs ys) (member : x ∈ xs) :
    ∃ y, (x, y) ∈ xs.zip ys ∧ y ∈ ys ∧ f x y := by
  induction matched with
  | nil => contradiction
  | cons relation _ ih =>
    rcases List.mem_cons.mp member with same | later
    · subst x
      exact ⟨_, by simp, by simp, relation⟩
    · obtain ⟨found, paired, listed, matched⟩ := ih later
      exact ⟨found, List.mem_cons_of_mem _ paired, List.mem_cons_of_mem _ listed, matched⟩

def WeightTableFor (histories : Histories) (table : List (String × Band)) (w : ℝ) : Prop :=
  ∃ left right, table = [(histories.first.name, left), (histories.second.name, right)] ∧
    Contains left w ∧ Contains right (1 - w)

noncomputable def updatedWeight (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (readouts : String → ℝ) (a b : ℝ) : ℝ :=
  conditionedMixtureWeight (firstWeight histories counts prior readouts) a b

def ConditioningFor (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (given : Conditioned) (qoi : Band) (readouts : String → ℝ) (a b : ℝ) : Prop :=
  let conditioned := fun table => 0 < mixture histories counts prior readouts a b ∧
    WeightTableFor histories table (updatedWeight histories counts prior readouts a b)
  (∃ entry ∈ given.cells, entry.1 = qoi ∧ ∀ table, entry.2 = some table → conditioned table) ∧
    ∀ table, given.historyProbabilities = some table → conditioned table

private theorem conditionedCell_sound {histories : Histories} {counts : Counts} {result : Replayed}
    {cell : CellReadouts} {row : Cell} {entry : Band × Option (List (String × Band))}
    {first second : Band} {readouts : String → ℝ} {a b : ℝ}
    (checked : replayConditionedCell histories counts result (cell, row) = some entry)
    (different : histories.first.name ≠ histories.second.name)
    (byHistory : row.byHistory = [(histories.first.name, first), (histories.second.name, second)])
    (mixed : mixOnCell histories counts result cell first second = some row.probability)
    (weights : ∀ name ∈ histories.names, 0 ≤ weight result.prior name)
    (masses : ∀ name ∈ histories.names,
      MassBound (fittedBand histories counts cell name) (fittedMass counts readouts name))
    (left : Contains first a) (right : Contains second b) :
    entry.1 = row.qoi ∧ ∀ table, entry.2 = some table →
      0 < mixture histories counts result.prior readouts a b ∧
      WeightTableFor histories table (updatedWeight histories counts result.prior readouts a b) := by
  unfold replayConditionedCell at checked
  dsimp only at checked
  split at checked
  next positive =>
    obtain ⟨band, reported, lower⟩ := (Option.any_eq_true _ _).mp positive
    have lowerPositive := of_decide_eq_true lower
    rw [reported] at mixed
    obtain ⟨_, enclosed, unit, wBound⟩ := mixOnCell_sound mixed weights masses left right
    have nonzero : 0 < mixture histories counts result.prior readouts a b :=
      lt_of_lt_of_le (by exact_mod_cast lowerPositive) enclosed.1
    have firstFound : row.byHistory.lookup histories.first.name = some first := by
      simp [byHistory]
    have otherFound : row.byHistory.lookup histories.second.name = some second := by
      simp [byHistory, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm different)]
    rw [firstFound] at checked
    obtain ⟨first', foundFirst, remaining⟩ := Option.bind_eq_some_iff.mp checked
    cases Option.some.inj foundFirst
    rw [otherFound] at remaining
    obtain ⟨second', foundSecond, remaining⟩ := Option.bind_eq_some_iff.mp remaining
    cases Option.some.inj foundSecond
    obtain ⟨_, nonnegative, returned⟩ := Option.bind_eq_some_iff.mp remaining
    have valid : 0 ≤ first.1 ∧ 0 ≤ second.1 := by simpa [guard] using nonnegative
    have bounded := conditionedMixtureWeight_enclosed unit wBound
      ⟨valid.1, left.1, left.2⟩ ⟨valid.2, right.1, right.2⟩ nonzero
    have eq := Option.some.inj returned
    subst entry
    refine ⟨rfl, fun table same => ?_⟩
    cases Option.some.inj same
    refine ⟨nonzero, _, _, rfl, bounded, ?_⟩
    simpa only [Contains, complementWeightBand, Rat.cast_sub, Rat.cast_one] using
      ⟨sub_le_sub_left bounded.2 (1 : ℝ), sub_le_sub_left bounded.1 (1 : ℝ)⟩
  next _ =>
    have eq : (row.qoi, none) = entry := Option.some.inj checked
    subst entry
    exact ⟨rfl, by simp⟩

private theorem replayConditioned_sound {histories : Histories} {counts : Counts} {result : Replayed}
    {cell : CellReadouts} {row : Cell} {event : Event} {given : Conditioned}
    {first second : Band} {readouts : String → ℝ} {a b : ℝ}
    (checked : replayConditioned histories counts result event = some given)
    (paired : (cell, row) ∈ result.cells.zip event.cells)
    (different : histories.first.name ≠ histories.second.name)
    (byHistory : row.byHistory = [(histories.first.name, first), (histories.second.name, second)])
    (mixed : mixOnCell histories counts result cell first second = some row.probability)
    (weights : ∀ name ∈ histories.names, 0 ≤ weight result.prior name)
    (masses : ∀ name ∈ histories.names,
      MassBound (fittedBand histories counts cell name) (fittedMass counts readouts name))
    (left : Contains first a) (right : Contains second b) :
    ConditioningFor histories counts result.prior given row.qoi readouts a b := by
  unfold replayConditioned at checked
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨cells, replayed, returned⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨entry, member, run⟩ :=
    forall2_left (mapM_some_relation (replayConditionedCell histories counts result) replayed) paired
  have bounded := conditionedCell_sound run different byHistory mixed weights masses left right
  split at returned
  next _ =>
    obtain ⟨firstHull, aggregatedFirst, more⟩ := Option.bind_eq_some_iff.mp returned
    obtain ⟨secondHull, aggregatedSecond, output⟩ := Option.bind_eq_some_iff.mp more
    have eq := Option.some.inj output
    subst given
    refine ⟨⟨entry, member, bounded.1, bounded.2⟩, ?_⟩
    intro table published
    cases Option.some.inj published
    have inFirst : entry.2.bind (fun row => row.lookup histories.first.name) ∈
        conditionedBands cells histories.first.name :=
      List.mem_map.mpr ⟨entry, member, rfl⟩
    obtain ⟨_, available⟩ := optionalHull_member aggregatedFirst inFirst
    obtain ⟨actual, hasTable, _⟩ := Option.bind_eq_some_iff.mp available
    obtain ⟨positive, leftBand, rightBand, exactTable, leftValue, rightValue⟩ := bounded.2 actual hasTable
    have firstMember : some leftBand ∈ conditionedBands cells histories.first.name := by
      simpa [hasTable, exactTable, List.lookup_cons] using inFirst
    have secondMember : some rightBand ∈ conditionedBands cells histories.second.name := by
      have present : entry.2.bind (fun row => row.lookup histories.second.name) ∈
          conditionedBands cells histories.second.name := List.mem_map.mpr ⟨entry, member, rfl⟩
      simpa [hasTable, exactTable, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm different)] using present
    exact ⟨positive, _, _, rfl, optionalHull_contains aggregatedFirst firstMember leftValue,
      optionalHull_contains aggregatedSecond secondMember rightValue⟩
  next _ =>
    have eq : Conditioned.mk cells none = given := Option.some.inj returned
    subst given
    exact ⟨⟨entry, member, bounded.1, bounded.2⟩, by simp⟩

def EventFor (ctx : Context) (histories : Histories) (counts : Counts) (prior : List (String × ℚ))
    (indices : ℕ × ℕ) (keep : Nat × Nat → Bool) (event : Event) (given : Option Conditioned := none) : Prop :=
  ∃ row ∈ event.cells, physicalOutput ctx.packet ∈ Icc (row.qoi.1 : ℝ) (row.qoi.2 : ℝ) ∧
    OriginalOrdering ctx.bits ctx.resultBits ctx.base histories.first.trajectory histories.second.trajectory
      ctx.registration (some ctx.groups) (physicalOutput ctx.packet) histories.first.name histories.second.name
      indices.1 indices.2 keep (fun readout a b =>
        (∃ first second, row.byHistory = [(histories.first.name, first), (histories.second.name, second)] ∧
          Contains first a ∧ Contains second b) ∧
        (∀ band, row.probability = some band → 0 < normalizer histories counts prior readout ∧
          Contains band (mixture histories counts prior readout a b)) ∧
        (∀ band, event.probability = some band → 0 < normalizer histories counts prior readout ∧
          Contains band (mixture histories counts prior readout a b)) ∧
        (∀ table, given = some table → ConditioningFor histories counts prior table row.qoi readout a b))

private theorem replayEvent_sound {ctx : Context} {pins : PosteriorCustody} {histories : Histories} {counts : Counts}
    {ages : List InnerAges} {result : Replayed} {indices : ℕ × ℕ} {keep : Nat × Nat → Bool}
    {event : Event} {given : Option Conditioned} {publication : Value}
    (fitted : CellConsequences ctx pins histories counts publication result)
    (checked : replayEvent ctx histories counts ages result indices keep = some event)
    (lag : ∀ table, given = some table → replayConditioned histories counts result event = some table) :
    EventFor ctx histories counts result.prior indices keep event given := by
  unfold replayEvent at checked
  obtain ⟨rows, ran, returned⟩ := Option.bind_eq_some_iff.mp checked
  have same := Option.some.inj returned
  subst event
  obtain ⟨cell, listed, continuum, weights⟩ := fitted.fittedAt
  obtain ⟨row, paired, member, computed⟩ :=
    zipped_member (mapM_some_relation (replayCell ctx histories counts ages result indices keep) ran) listed
  unfold replayCell at computed
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨first, checkedFirst, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨second, checkedSecond, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨value, mixed, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have label := Option.some.inj returned
  subst row
  refine ⟨_, member, continuum, originalPair_with_ordering weights
    (orderBand_sound checkedFirst) (orderBand_sound checkedSecond) continuum ?_⟩
  intro readout a b masses left right
  have point band (eq : value = some band) : 0 < normalizer histories counts result.prior readout ∧
      Contains band (mixture histories counts result.prior readout a b) := by
    have outcome := mixOnCell_sound (mixed.trans (congrArg some eq)) fitted.weights masses left right
    exact ⟨outcome.1, outcome.2.1⟩
  refine ⟨⟨first, second, rfl, left, right⟩, point, ?_, ?_⟩
  · intro band reported
    dsimp only at reported
    split at reported
    next _ =>
      have present : value ∈ rows.map Cell.probability := List.mem_map.mpr ⟨_, member, rfl⟩
      obtain ⟨piece, available⟩ := optionalHull_member reported present
      have bounded := point piece available
      exact ⟨bounded.1, optionalHull_contains reported (available ▸ present) bounded.2⟩
    next _ => contradiction
  · intro table selected
    exact replayConditioned_sound (lag table selected) paired fitted.distinct rfl mixed
      fitted.weights masses left right

def Consequences (ctx : Context) (histories : Histories) (counts : Counts) (projection : Projection) : Prop :=
  ∃ prior, FittedReadouts.likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧
    (∀ pair ∈ projection.pairs, ∀ order ∈ pair.orderings, ∃ keep, selectOrder order.1 = some keep ∧
      EventFor ctx histories counts prior pair.groupIndices keep order.2) ∧
    (∀ window ∈ projection.windows, EventFor ctx histories counts prior
      (window.registration.1, window.registration.2.1)
      (ageLagWindow window.registration.2.2.1 window.registration.2.2.2) window.event (some window.historyGiven))

theorem replayFromPosterior_sound {ctx : Context} {pins : PosteriorCustody} {histories : Histories} {counts : Counts}
    {ages : List InnerAges} {publication : Value} {result : Replayed} {projection : Projection}
    (fitted : CellConsequences ctx pins histories counts publication result)
    (accepted : replayFromPosterior ctx pins histories counts ages result publication = some projection) :
    Consequences ctx histories counts projection := by
  unfold replayFromPosterior at accepted
  obtain ⟨_, _, remaining⟩ := Option.bind_eq_some_iff.mp accepted
  obtain ⟨decoded, _, remaining⟩ := Option.bind_eq_some_iff.mp remaining
  obtain ⟨_, checked, returned⟩ := Option.bind_eq_some_iff.mp remaining
  have same : decoded = projection := Option.some.inj returned
  subst projection
  have all : decoded.pairs.all (fun pair =>
      pair.orderings.all (checkOrder ctx histories counts ages result pair.groupIndices)) = true ∧
      decoded.windows.all (checkWindow ctx histories counts ages result) = true := by
    simpa [guard] using checked
  refine ⟨result.prior, fitted.registeredPrior, ?_, ?_⟩
  · intro pair member order listed
    have ran := List.all_eq_true.mp (List.all_eq_true.mp all.1 pair member) order listed
    obtain ⟨keep, chosen, accepted⟩ := (Option.any_eq_true _ _).mp ran
    exact ⟨keep, chosen, replayEvent_sound fitted (of_decide_eq_true accepted) (by simp)⟩
  · intro window member
    have ran := List.all_eq_true.mp all.2 window member
    simp only [checkWindow, decide_eq_true_eq] at ran
    exact replayEvent_sound fitted ran.1 (fun _ same => Option.some.inj same ▸ ran.2)

theorem replay_sound {ctx : Context} {pins : PosteriorCustody} {histories : Histories} {counts : Counts}
    {ages : List InnerAges} {publication : Value} {projection : Projection}
    (fem : QoI ctx.packet ctx.lower ctx.upper)
    (fossils : ∀ name ∈ histories.names,
      MassBound (E2EFossilPosterior.fittedHistoryBand counts.publication counts.terms name)
        (E2EFossilPosterior.originalCountProduct counts.terms name))
    (accepted : replay ctx pins histories counts ages publication = some projection) :
    Consequences ctx histories counts projection := by
  obtain ⟨_, fitted, checked⟩ := Option.bind_eq_some_iff.mp accepted
  exact replayFromPosterior_sound (replayWithCells_sound fem fossils fitted) checked

theorem original_registered_ordering {ctx : Context} {pins : PosteriorCustody}
    {histories : Histories} {counts : Counts} {ages : List InnerAges} {projection : Projection}
    {bytes : SharedAgeFitPublication.OriginalDocuments} {ids : OriginalIdentities}
    {numerical request registration affine basePublication inverse : Value}
    {claim : GeoLean.FEM.MixedSquareReplay.Claim} {r : RegisteredFEMPublication.Replay}
    {observationPins contextBytes observationContext fossils roster observations}
    (sources : SharedAgeFitPublication.SourceBinding ctx bytes ids [histories.first, histories.second]
      numerical request registration affine basePublication inverse claim r)
    (contextSource : Grammar.ByteDocument contextBytes observationContext)
    (observed : E2EObservationReplay.Checks observationPins ctx.protocol observationContext
      bytes.chronology fossils roster observations counts.terms counts.publication)
    (fitted : E2EFossilPosterior.FitChecks counts.publication counts.terms)
    (accepted : replay ctx pins histories counts ages inverse = some projection) :
    Grammar.ByteDocument bytes.inverse inverse ∧
    E2EObservationReplay.FromOriginal observationPins bytes.protocol contextBytes bytes.chronology
      fossils counts.publication ∧ Consequences ctx histories counts projection := by
  obtain ⟨original, _, _, bounded⟩ :=
    E2EFossilPosterior.original_fitted_counts sources.protocolSource contextSource observed fitted
  refine ⟨sources.inverseSource, original, replay_sound ?_ (fun name _ => bounded name) accepted⟩
  rw [← sources.bounds.1, ← sources.bounds.2]
  exact sources.fem.enclosures.continuumOutput

#print axioms replay_sound
#print axioms original_registered_ordering

end GeoLean.Dynamics.SharedAgeOrderingPublication
