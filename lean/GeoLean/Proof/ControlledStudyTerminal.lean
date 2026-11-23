import GeoLean.Proof.ControlledStudyCoverage
import GeoLean.Dynamics.AffineTerminalEnclosure

/-! Compare published forward bands with the certified endpoint of each
original fitted trajectory. Shared names and FEM input alone do not identify
the two implementations' reservoir laws. -/
namespace GeoLean.Proof.ControlledStudyTerminal

open GeoLean.Dynamics GeoLean.Statistics
open GeoLean.Dynamics.ForcedMultirateHistory
open GeoLean.Dynamics.ForcedSharedAgeSupport (candidateRegistration)
open GeoLean.Dynamics.ForcedSharedAgeSupport.FittedReadouts (TrajectoryAt likelihoodPrior pairedLikelihood)
open GeoLean.Dynamics.FEMForcingTransfer (Registration QoI TransferConditions couple)
open GeoLean.Dynamics.SharedAgeFitPublication (Context HistoryInput)
open GeoLean.Statistics.SharedHistoryCoverage GeoLean.Proof.ControlledStudyCoverage

abbrev Rows := List (String × (ℚ × ℚ) × (ℚ × ℚ))

def ContainsCoordinate (band : ℚ × ℚ) (center radius : ℚ) : Prop :=
  band.1 ≤ center - radius ∧ center + radius ≤ band.2

instance (band : ℚ × ℚ) (center radius : ℚ) : Decidable (ContainsCoordinate band center radius) := by
  unfold ContainsCoordinate
  infer_instance

def DisjointCoordinate (band : ℚ × ℚ) (center radius : ℚ) : Prop :=
  center + radius < band.1 ∨ band.2 < center - radius

instance (band : ℚ × ℚ) (center radius : ℚ) : Decidable (DisjointCoordinate band center radius) := by
  unfold DisjointCoordinate
  infer_instance

inductive Refusal where
  | base | original | enclosure | forcing | row | horizon | negativeRadius | disjoint | containment
  deriving DecidableEq, Repr

structure BoundRow (state : State) (time : ℚ) (name : String) (rows : Rows) where
  selected : String × (ℚ × ℚ) × (ℚ × ℚ)
  unique : rows.filter (fun row => row.1 == name) = [selected]
  atTime : state.time = time
  slow : ContainsCoordinate selected.2.1 state.value.slow state.totalError
  fast : ContainsCoordinate selected.2.2 state.value.fast state.totalError

def checkRow (state : State) (time : ℚ) (name : String) (rows : Rows) :
    Except Refusal (BoundRow state time name rows) := do
  let .isTrue atTime := inferInstanceAs (Decidable (state.time = time)) | .error .horizon
  unless 0 ≤ state.totalError do throw .negativeRadius
  match unique : rows.filter (fun row => row.1 == name) with
  | [selected] =>
    let r := state.totalError
    if DisjointCoordinate selected.2.1 state.value.slow r ∨ DisjointCoordinate selected.2.2 state.value.fast r then
      throw .disjoint
    let .isTrue slow := inferInstanceAs (Decidable (ContainsCoordinate selected.2.1 state.value.slow r)) |
      .error .containment
    let .isTrue fast := inferInstanceAs (Decidable (ContainsCoordinate selected.2.2 state.value.fast r)) |
      .error .containment
    return ⟨selected, unique, atTime, slow, fast⟩
  | _ => throw .row

private theorem coordinate_in_band {band : ℚ × ℚ} {center radius : ℚ} {value : ℝ}
    (contains : ContainsCoordinate band center radius) (distance : |(center : ℝ) - value| ≤ (radius : ℝ)) :
    (⟨band.1, band.2⟩ : Band).Contains value := by
  have lower : (band.1 : ℝ) ≤ (center : ℝ) - (radius : ℝ) := by exact_mod_cast contains.1
  have upper : (center : ℝ) + (radius : ℝ) ≤ (band.2 : ℝ) := by exact_mod_cast contains.2
  obtain ⟨left, right⟩ := abs_le.mp distance
  exact ⟨by linarith, by linarith⟩

theorem DisjointCoordinate.excludes {band : ℚ × ℚ} {center radius : ℚ} {value : ℝ}
    (disjoint : DisjointCoordinate band center radius) (distance : |(center : ℝ) - value| ≤ (radius : ℝ)) :
    ¬ (⟨band.1, band.2⟩ : Band).Contains value := by
  obtain ⟨left, right⟩ := abs_le.mp distance
  intro member
  rcases disjoint with below | above
  · have gap : (center : ℝ) + (radius : ℝ) < (band.1 : ℝ) := by exact_mod_cast below
    linarith [member.1]
  · have gap : (band.2 : ℝ) < (center : ℝ) - (radius : ℝ) := by exact_mod_cast above
    linarith [member.2]

theorem BoundRow.encloses {state time name rows} (checked : BoundRow state time name rows)
    {solution : ℝ → RealPoint}
    (endpoint : dist state.value.real (solution (state.time : ℝ)) ≤ (state.totalError : ℝ))
    {slow fast : ℚ × ℚ} (member : (name, slow, fast) ∈ rows) :
    (⟨slow.1, slow.2⟩ : Band).Contains (solution (time : ℝ)).1 ∧
    (⟨fast.1, fast.2⟩ : Band).Contains (solution (time : ℝ)).2 := by
  have found : (name, slow, fast) ∈ rows.filter (fun row => row.1 == name) :=
    List.mem_filter.mpr ⟨member, by simp⟩
  rw [checked.unique] at found
  have same : (name, slow, fast) = checked.selected := List.mem_singleton.mp found
  have slowRow : slow = checked.selected.2.1 := congrArg (·.2.1) same
  have fastRow : fast = checked.selected.2.2 := congrArg (·.2.2) same
  have distances : |(state.value.slow : ℝ) - (solution (time : ℝ)).1| ≤ (state.totalError : ℝ) ∧
      |(state.value.fast : ℝ) - (solution (time : ℝ)).2| ≤ (state.totalError : ℝ) := by
    simpa only [checked.atTime, Point.real, Prod.dist_eq, Real.dist_eq, max_le_iff] using endpoint
  exact ⟨coordinate_in_band (slowRow.symm ▸ checked.slow) distances.1,
    coordinate_in_band (fastRow.symm ▸ checked.fast) distances.2⟩

/-- The same decoded horizon with a polynomial center and separately propagated
initial, truncation and forcing errors. The registered degree bounds the work. -/
def refinedState (h : History) (result : Result) (reg : Registration) (lower upper : ℚ) : State :=
  let duration := result.final.time - h.initial.time
  let growth := GeoLean.Nonlinear.rationalExpUpper h.degree (h.model.lipschitz * duration)
  let factor := integratedGrowth h.model.lipschitz duration growth
  ⟨result.final.time, AffineTerminalEnclosure.center h.model h.initial.value h.degree duration, growth,
    AffineTerminalEnclosure.radius h.model h.initial.value h.degree h.degree duration h.initial.numerical 0,
    AffineTerminalEnclosure.forcingRadius reg h.model lower upper * factor⟩

def RefinementTail (h : History) (result : Result) : Prop :=
  h.model.lipschitz * (result.final.time - h.initial.time) / ((h.degree : ℚ) + 2) < 1

instance (h : History) (result : Result) : Decidable (RefinementTail h result) := by
  unfold RefinementTail
  infer_instance

inductive Endpoint (h : History) (result : Result) (reg : Registration) (lower upper time : ℚ)
    (name : String) (rows : Rows) where
  | published (row : BoundRow result.final time name rows)
  | refined (tail : RefinementTail h result) (row : BoundRow (refinedState h result reg lower upper) time name rows)

def checkEndpoint (h : History) (result : Result) (reg : Registration) (lower upper time : ℚ)
    (name : String) (rows : Rows) : Except Refusal (Endpoint h result reg lower upper time name rows) := do
  match checkRow result.final time name rows with
  | .ok row => return .published row
  | .error .containment =>
    let .isTrue tail := inferInstanceAs (Decidable (RefinementTail h result)) | .error .containment
    return .refined tail (← checkRow (refinedState h result reg lower upper) time name rows)
  | .error reason => throw reason

structure CheckedHistory (ctx : Context) (base : OriginalHistory) (input : HistoryInput)
    (forward : E2EForwardPublication.Projection) where
  original : OriginalHistory
  decoded : decodeOriginalHistory ctx.bits ctx.resultBits input.trajectory = some original
  result : Result
  replayed : original.replayEnclosure = some result
  forcing : TransferConditions (candidateRegistration ctx.registration base.history original.history)
    ctx.packet original.history ctx.lower ctx.upper
  endpoint : Endpoint original.history result (candidateRegistration ctx.registration base.history original.history)
    ctx.lower ctx.upper forward.terminalTime input.name forward.terminals

def checkHistory (ctx : Context) (base : OriginalHistory) (input : HistoryInput)
    (forward : E2EForwardPublication.Projection) : Except Refusal (CheckedHistory ctx base input forward) := do
  match decoded : decodeOriginalHistory ctx.bits ctx.resultBits input.trajectory with
  | none => throw .original
  | some original =>
    match replayed : original.replayEnclosure with
    | none => throw .enclosure
    | some result =>
      let .isTrue forcing := inferInstanceAs (Decidable (TransferConditions
        (candidateRegistration ctx.registration base.history original.history) ctx.packet original.history
        ctx.lower ctx.upper)) | .error .forcing
      let endpoint ← checkEndpoint original.history result
        (candidateRegistration ctx.registration base.history original.history) ctx.lower ctx.upper
        forward.terminalTime input.name forward.terminals
      return ⟨original, decoded, result, replayed, forcing, endpoint⟩

theorem CheckedHistory.encloses {ctx base input forward} (checked : CheckedHistory ctx base input forward)
    (fem : QoI ctx.packet ctx.lower ctx.upper) {candidate : OriginalHistory} {solution : ℝ → RealPoint}
    (decoded : decodeOriginalHistory ctx.bits ctx.resultBits input.trajectory = some candidate)
    (trace : TrajectoryAt ctx.registration base candidate (FEMReservoirSampling.physicalOutput ctx.packet) solution)
    {slow fast : ℚ × ℚ} (member : (input.name, slow, fast) ∈ forward.terminals) :
    (⟨slow.1, slow.2⟩ : Band).Contains (solution (forward.terminalTime : ℝ)).1 ∧
    (⟨fast.1, fast.2⟩ : Band).Contains (solution (forward.terminalTime : ℝ)).2 := by
  have same : candidate = checked.original := Option.some.inj (decoded.symm.trans checked.decoded)
  subst candidate
  have original := OriginalHistory.replayEnclosure_checked checked.replayed
  cases checked.endpoint with
  | published row =>
    have coupled := couple fem (History.checked_enclosure_sound original) checked.forcing
    exact row.encloses (FEMReservoirSampling.publishedTrajectory_at coupled trace.1 trace.2).1 member
  | refined tail row =>
    have endpoint := AffineTerminalEnclosure.history_endpoint checked.original.history.degree original tail
      (FEMReservoirSampling.physicalOutput_mem fem) checked.forcing trace.1 trace.2
    apply row.encloses _ member
    convert endpoint using 1
    simp only [State.totalError, refinedState, AffineTerminalEnclosure.radius, add_zero]
    push_cast
    ring

structure CheckedPair (result : SharedStudyCoverage.Replayed) where
  base : OriginalHistory
  baseDecoded : let ctx := result.study.inverse.inputs.context
    decodeOriginalHistory ctx.bits ctx.resultBits ctx.base = some base
  first : CheckedHistory result.study.inverse.inputs.context base result.study.inverse.inputs.histories.first
    result.study.forward.forward.projection
  second : CheckedHistory result.study.inverse.inputs.context base result.study.inverse.inputs.histories.second
    result.study.forward.forward.projection

def checkPair (result : SharedStudyCoverage.Replayed) : Except Refusal (CheckedPair result) := do
  let inputs := result.study.inverse.inputs
  let ctx := inputs.context
  let forward := result.study.forward.forward.projection
  match baseDecoded : decodeOriginalHistory ctx.bits ctx.resultBits ctx.base with
  | none => throw .base
  | some base =>
    let first ← checkHistory ctx base inputs.histories.first forward
    let second ← checkHistory ctx base inputs.histories.second forward
    return ⟨base, baseDecoded, first, second⟩

def VerifiedPairCoverage (result : SharedStudyCoverage.Replayed) (witnesses : SharedAgeInverseInputs.Witnesses)
    (prior : List (String × ℚ))
    (retain : Words result.statistics.fitted.design → Fin result.statistics.fitted.design.params.count → Bool) : Prop :=
  let inverse := result.study.inverse
  let histories := inverse.inputs.histories
  let counts := inverse.inputs.counts witnesses
  OnOriginalPair result (fun roster first second left right =>
    let readouts := pairedLikelihood histories.first.name histories.second.name roster first second left right
    let posterior := inverse.result.projection.posterior
    let weight := posteriorWeight histories counts prior readouts result.statistics.fitted.first
    SharedAgePosteriorPublication.PosteriorFor histories counts prior posterior readouts ∧
    0 < SharedAgePosteriorPublication.normalizer histories counts prior readouts ∧
    TerminalRows result left right ∧ Simultaneous result weight left right retain)

/-- The coverage root applies to the same fitted traces once both original
terminal enclosures have checked against their selected output rows. -/
theorem checked_terminal_coverage {limits bits resultBits pins raw witnesses result}
    (study : SharedStudyCoverage.Evidence limits bits resultBits pins raw witnesses result)
    (order : HistoryOrder result.statistics.fitted result.study.inverse.inputs.histories.names)
    (endpoints : CheckedPair result)
    (retain : Words result.statistics.fitted.design → Fin result.statistics.fitted.design.params.count → Bool) :
    result.statistics.published = expectedStatistics result.statistics.fitted.design result.statistics.counts ∧
    (19/20 : ℚ) ≤ result.statistics.published.coverage ∧
    ∃ prior, let ctx := result.study.inverse.inputs.context
      likelihoodPrior ctx.bits ctx.protocol ctx.alignment = some prior ∧
      VerifiedPairCoverage result witnesses prior retain := by
  let inputs := result.study.inverse.inputs
  let ctx := inputs.context
  have fem : QoI ctx.packet ctx.lower ctx.upper := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, checked, _, _, _⟩ := study.study.forward
    have enclosure := checked.enclosures.continuumOutput
    obtain ⟨packet, _, lower, upper, _⟩ := study.study.sameModel
    rw [packet, lower, upper] at enclosure
    exact enclosure
  have names : result.study.inverse.inputs.histories.first.name = result.statistics.fitted.first ∧
      result.study.inverse.inputs.histories.second.name = result.statistics.fitted.second := by
    simpa [HistoryOrder, SharedAgePosteriorPublication.Histories.names] using order
  obtain ⟨published, minimum, prior, fromOriginal, fitted⟩ := registered_pair_coverage study order retain
  obtain ⟨base, first, second, roster, baseDecoded, firstDecoded, secondDecoded, groups, existsPair, claim⟩ := fitted
  have sameBase : base = endpoints.base := Option.some.inj (baseDecoded.symm.trans endpoints.baseDecoded)
  subst base
  refine ⟨published, minimum, prior, fromOriginal, _, first, second, roster, baseDecoded, firstDecoded,
    secondDecoded, groups, existsPair, ?_⟩
  intro left right leftLaw rightLaw
  obtain ⟨posterior, normalizer, coverage⟩ := claim left right leftLaw rightLaw
  have terminal : TerminalRows result left right := by
    constructor
    · intro slow fast member
      exact endpoints.first.encloses fem firstDecoded leftLaw (by simpa only [names.1] using member)
    · intro slow fast member
      exact endpoints.second.encloses fem secondDecoded rightLaw (by simpa only [names.2] using member)
  exact ⟨posterior, normalizer, terminal, coverage terminal⟩

#print axioms BoundRow.encloses
#print axioms DisjointCoordinate.excludes
#print axioms CheckedHistory.encloses
#print axioms checked_terminal_coverage

end GeoLean.Proof.ControlledStudyTerminal
