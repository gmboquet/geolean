import GeoLean.RiverFormation.R01.InitiationEnclosure
import GeoLean.Wire.Graph.ReferenceNodes

/-! Chronological composition of the original R01 finite work and contact clocks. -/

namespace GeoLean.RiverFormation.R01.InitiationOriginals

open GeoLean.RiverFormation.R01.InitiationTrigger
open MeasureTheory Set

noncomputable section

private def LowerSound (work : ℝ → ℝ) (threshold : ℚ) (start finish : ℝ) (clock : Clock) : Prop :=
  match clock.hit with
  | none => clock.work < threshold
  | some time => (time : ℝ) ∈ Icc start finish ∧ (threshold : ℝ) ≤ work time

private def UpperSound (work : ℝ → ℝ) (threshold : ℚ) (start finish : ℝ) (clock : Clock) : Prop :=
  match clock.hit with
  | none => clock.work < threshold ∧ ∀ time ∈ Icc start finish, work time < (threshold : ℝ)
  | some contact => (contact : ℝ) ∈ Icc start finish ∧
      ∀ time ∈ Icc start finish, time < (contact : ℝ) → work time < (threshold : ℝ)

private theorem advanceLower {work : ℝ → ℝ} {start : ℝ} {clock : Clock} {window : Band} {threshold rate : ℚ}
    (starts : start ≤ (window.lower : ℝ)) (ordered : window.lower < window.upper)
    (prior : LowerSound work threshold start window.lower clock)
    (bound : ∀ time ∈ Icc (window.lower : ℝ) (window.upper : ℝ),
      (clock.work : ℝ) + (rate : ℝ) * (time - (window.lower : ℝ)) ≤ work time) :
    LowerSound work threshold start window.upper (clock.advance window threshold rate) := by
  have realOrdered : (window.lower : ℝ) ≤ (window.upper : ℝ) := by exact_mod_cast ordered.le
  cases original : clock.hit with
  | some contact =>
    obtain ⟨member, reaches⟩ := show (contact : ℝ) ∈ Icc start window.lower ∧ (threshold : ℝ) ≤ work contact by
      simpa [LowerSound, original] using prior
    simpa [LowerSound, Clock.advance, original] using
      And.intro (show (contact : ℝ) ∈ Icc start window.upper from ⟨member.1, member.2.trans realOrdered⟩) reaches
  | none =>
    have below : clock.work < threshold := by simpa [LowerSound, original] using prior
    by_cases reached : threshold ≤ clock.work + rate * (window.upper - window.lower)
    · obtain ⟨hit, inside, workEqual, _⟩ := Clock.firstInWindow clock window threshold rate original ordered below reached
      have member : ((window.lower + (threshold - clock.work) / rate : ℚ) : ℝ) ∈
          Icc (window.lower : ℝ) (window.upper : ℝ) := ⟨inside.1.le, inside.2⟩
      simp only [LowerSound, hit]
      refine ⟨⟨starts.trans member.1, member.2⟩, ?_⟩
      rw [← workEqual]
      exact bound _ member
    · simpa [LowerSound, Clock.advance, original, reached] using lt_of_not_ge reached

private theorem advanceUpper {work : ℝ → ℝ} {start : ℝ} {clock : Clock} {window : Band} {threshold rate : ℚ}
    (starts : start ≤ (window.lower : ℝ)) (ordered : window.lower < window.upper) (rateNonnegative : 0 ≤ rate)
    (prior : UpperSound work threshold start window.lower clock)
    (bound : ∀ time ∈ Icc (window.lower : ℝ) (window.upper : ℝ),
      work time ≤ (clock.work : ℝ) + (rate : ℝ) * (time - (window.lower : ℝ))) :
    UpperSound work threshold start window.upper (clock.advance window threshold rate) := by
  have realOrdered : (window.lower : ℝ) ≤ (window.upper : ℝ) := by exact_mod_cast ordered.le
  cases original : clock.hit with
  | some contact =>
    simp only [UpperSound, original] at prior
    simp only [UpperSound, Clock.advance, original, Option.isNone, Bool.false_and, Bool.false_eq_true, if_false]
    refine ⟨⟨prior.1.1, prior.1.2.trans realOrdered⟩, ?_⟩
    intro time member early
    exact prior.2 time ⟨member.1, early.le.trans prior.1.2⟩ early
  | none =>
    simp only [UpperSound, original] at prior
    by_cases reached : threshold ≤ clock.work + rate * (window.upper - window.lower)
    · obtain ⟨hit, inside, _, before⟩ := Clock.firstInWindow clock window threshold rate original ordered prior.1 reached
      simp only [UpperSound, hit]
      refine ⟨⟨starts.trans inside.1.le, inside.2⟩, ?_⟩
      intro time member early
      by_cases left : time ≤ (window.lower : ℝ)
      · exact prior.2 time ⟨member.1, left⟩
      · exact (bound time ⟨(lt_of_not_ge left).le, member.2⟩).trans_lt (before time early)
    · have finalBelow : clock.work + rate * (window.upper - window.lower) < threshold := lt_of_not_ge reached
      have finalReal : (clock.work : ℝ) + (rate : ℝ) * ((window.upper : ℝ) - (window.lower : ℝ)) <
          (threshold : ℝ) := by exact_mod_cast finalBelow
      have realNonnegative : (0 : ℝ) ≤ rate := by exact_mod_cast rateNonnegative
      have noHit : (clock.advance window threshold rate).hit = none := by
        simp [Clock.advance, original, reached]
      rw [UpperSound, noHit]
      refine ⟨finalBelow, ?_⟩
      intro time member
      by_cases left : time ≤ (window.lower : ℝ)
      · exact prior.2 time ⟨member.1, left⟩
      · have endpoint := add_le_add_left
          (mul_le_mul_of_nonneg_left (sub_le_sub_right member.2 (window.lower : ℝ)) realNonnegative) (clock.work : ℝ)
        exact (bound time ⟨(lt_of_not_ge left).le, member.2⟩).trans_lt (endpoint.trans_lt finalReal)

private structure PrefixSound (work : ℝ → ℝ) (threshold : ℚ) (start finish : ℚ) (clock : TargetClock) : Prop where
  ordered : start ≤ finish
  endpoint : (⟨clock.low.work, clock.high.work⟩ : Band).Encloses (work finish)
  lower : LowerSound work threshold start finish clock.low
  upper : UpperSound work threshold start finish clock.high

private theorem CheckedWindows.coverOrdered {chart : Chart} {segments : List Segment}
    (windows : CheckedWindows chart segments) {start finish : ℚ} (coverage : covers start finish segments = true) :
    start ≤ finish := by
  induction windows generalizing start with
  | nil => exact (beq_iff_eq.mp coverage).le
  | cons flow _ ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq] at coverage
    exact coverage.1.symm.le.trans (flow.ordered.le.trans (ih coverage.2))

private theorem subintervalIntegrable {rate : ℝ → ℝ} {start finish left right : ℝ}
    (integrable : IntervalIntegrable rate volume start finish) (starts : start ≤ left)
    (ordered : left ≤ right) (ends : right ≤ finish) : IntervalIntegrable rate volume left right := by
  apply integrable.mono_set
  rw [uIcc_of_le ordered, uIcc_of_le (starts.trans (ordered.trans ends))]
  exact Icc_subset_Icc starts ends

variable {chart : Chart}

def CheckedWindows.Realizes (network : CheckedChart chart) (target : Target)
    (runoff actual : ℝ → Fin chart.cells.length → ℝ) (slope : ℝ → ℝ) :
    {segments : List Segment} → CheckedWindows chart segments → Prop
  | _, .nil => True
  | _, @CheckedWindows.cons _ segment _ _ rest =>
    (∀ instant ∈ Ioo (segment.window.lower : ℝ) (segment.window.upper : ℝ),
      (∀ cell, (segment.supplied chart cell).Encloses (runoff instant cell)) ∧
        network.real.Routes (runoff instant) (actual instant) ∧ target.cell.slope.Encloses (slope instant)) ∧
    Realizes network target runoff actual slope rest

def Target.workRate (target : Target) {cells : ℕ} (node : Fin cells)
    (actual : ℝ → Fin cells → ℝ) (slope : ℝ → ℝ) (instant : ℝ) : ℝ :=
  excessPower target.factor (slope instant) (actual instant node) target.critical

private theorem CheckedWindows.runSound {segments : List Segment} (windows : CheckedWindows chart segments)
    (network : CheckedChart chart) (target : Target) (node : Fin chart.cells.length)
    (runoff actual : ℝ → Fin chart.cells.length → ℝ) (slope : ℝ → ℝ)
    {start finish current : ℚ} (initial : TargetClock)
    (prior : PrefixSound (workAt (target.workRate node actual slope) 0 start) target.threshold start current initial)
    (coverage : covers current finish segments = true)
    (integrable : IntervalIntegrable (target.workRate node actual slope) volume (start : ℝ) (finish : ℝ))
    (runtime : windows.Realizes network target runoff actual slope) :
    PrefixSound (workAt (target.workRate node actual slope) 0 start) target.threshold start finish
      (windows.run target node initial) := by
  induction windows generalizing current initial with
  | nil =>
    have same : current = finish := beq_iff_eq.mp coverage
    subst current
    exact prior
  | @cons segment rest flow tail ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq] at coverage
    rcases coverage with ⟨rfl, restCoverage⟩
    have tailOrdered := tail.coverOrdered restCoverage
    have startReal : (start : ℝ) ≤ (segment.window.lower : ℝ) := by exact_mod_cast prior.ordered
    have endReal : (segment.window.upper : ℝ) ≤ (finish : ℝ) := by exact_mod_cast tailOrdered
    have ordered : (segment.window.lower : ℝ) ≤ (segment.window.upper : ℝ) := by exact_mod_cast flow.ordered.le
    let rates := target.rates (flow.discharge node)
    let rate := target.workRate node actual slope
    let work := workAt rate 0 start
    have prefixIntegrable : IntervalIntegrable rate volume (start : ℝ) (segment.window.lower : ℝ) :=
      subintervalIntegrable integrable le_rfl startReal (ordered.trans endReal)
    have bounds : ∀ time ∈ Icc (segment.window.lower : ℝ) (segment.window.upper : ℝ),
        (initial.low.work : ℝ) + (rates.lower : ℝ) * (time - (segment.window.lower : ℝ)) ≤ work time ∧
        work time ≤ (initial.high.work : ℝ) + (rates.upper : ℝ) * (time - (segment.window.lower : ℝ)) := by
      intro time covered
      have localIntegrable : IntervalIntegrable rate volume (segment.window.lower : ℝ) time :=
        subintervalIntegrable integrable startReal covered.1 (covered.2.trans endReal)
      have result := flow.workEnclosed network target node runoff actual slope covered prior.endpoint
        (fun instant within => runtime.1 instant ⟨within.1, within.2.trans_le covered.2⟩) localIntegrable
      dsimp only [work]
      rw [workAt_append (initial := 0) prefixIntegrable localIntegrable]
      exact result
    have next : PrefixSound work target.threshold start segment.window.upper (initial.advance target flow node) := by
      refine ⟨prior.ordered.trans flow.ordered.le, ?_, ?_, ?_⟩
      · change (⟨(initial.low.advance segment.window target.threshold rates.lower).work,
            (initial.high.advance segment.window target.threshold rates.upper).work⟩ : Band).Encloses (work segment.window.upper)
        simpa only [Band.Encloses, Clock.workEndpoint] using bounds _ ⟨ordered, le_rfl⟩
      · exact advanceLower startReal flow.ordered prior.lower (fun time covered => (bounds time covered).1)
      · exact advanceUpper startReal flow.ordered (le_max_left _ _) prior.upper (fun time covered => (bounds time covered).2)
    exact ih (initial.advance target flow node) next restCoverage runtime.2

/-- The exact report describes the real work and first threshold reach under the stated realization. -/
structure HorizonSound (work : ℝ → ℝ) (threshold start finish : ℝ) (row : TargetReport) : Prop where
  finalWork : row.finalWork.Encloses (work finish)
  contact : match row.outcome, row.possible, row.guaranteed with
    | .initiation, some possible, some guaranteed =>
      ∃ first ∈ Icc start finish, (possible : ℝ) ≤ first ∧ first ≤ (guaranteed : ℝ) ∧
        threshold ≤ work first ∧ ∀ time ∈ Icc start finish, time < first → work time < threshold
    | .noInitiation, none, none => ∀ time ∈ Icc start finish, work time < threshold
    | .unresolved, some possible, none => (possible : ℝ) ∈ Icc start finish ∧
        ∀ time ∈ Icc start finish, time < (possible : ℝ) → work time < threshold
    | _, _, _ => False

private theorem Clock.resultSound {work : ℝ → ℝ} {threshold start finish : ℚ} {clock : TargetClock}
    (composed : PrefixSound work threshold start finish clock) (expected : Outcome)
    (continuous : ContinuousOn work (Icc (start : ℝ) (finish : ℝ))) :
    HorizonSound work threshold start finish (clock.result expected) := by
  refine ⟨composed.endpoint, ?_⟩
  have lower := composed.lower
  have upper := composed.upper
  cases lowHit : clock.low.hit with
  | none =>
    cases highHit : clock.high.hit with
    | none =>
      simp only [UpperSound, highHit] at upper
      simpa [TargetClock.result, lowHit, highHit] using upper.2
    | some possible =>
      simpa [TargetClock.result, lowHit, highHit, UpperSound] using upper
  | some guaranteed =>
    simp only [LowerSound, lowHit] at lower
    cases highHit : clock.high.hit with
    | none =>
      simp only [UpperSound, highHit] at upper
      exact False.elim ((not_lt_of_ge lower.2) (upper.2 guaranteed lower.1))
    | some possible =>
      simp only [TargetClock.result, lowHit, highHit, Option.isSome, if_true]
      simp only [UpperSound, highHit] at upper
      let reached := work ⁻¹' Ici (threshold : ℝ) ∩ Icc (start : ℝ) (finish : ℝ)
      obtain ⟨closedSet, isClosed, equal⟩ := continuousOn_iff_isClosed.mp continuous _ isClosed_Ici
      have compact : IsCompact reached := by
        change IsCompact (work ⁻¹' Ici (threshold : ℝ) ∩ Icc (start : ℝ) (finish : ℝ))
        rw [equal, Set.inter_comm]
        exact isCompact_Icc.inter_right isClosed
      have reachedBy : (guaranteed : ℝ) ∈ reached := ⟨lower.2, lower.1⟩
      obtain ⟨first, member, least⟩ := compact.exists_isLeast ⟨guaranteed, reachedBy⟩
      refine ⟨first, member.2, ?_, least reachedBy, member.1, ?_⟩
      · by_contra! early
        exact (not_lt_of_ge member.1) (upper.2 first member.2 early)
      · intro time memberTime earlier
        exact lt_of_not_ge fun hit => (not_le_of_gt earlier) (least ⟨hit, memberTime⟩)

theorem Prepared.targetSound {inputs : Inputs} (prepared : Prepared inputs) (target : Target)
    (node : Fin inputs.chart.cells.length) (runoff actual : ℝ → Fin inputs.chart.cells.length → ℝ)
    (slope : ℝ → ℝ)
    (runtime : prepared.windows.Realizes prepared.chart target runoff actual slope)
    (integrable : IntervalIntegrable (target.workRate node actual slope) volume
      (inputs.request.window.lower : ℝ) (inputs.request.window.upper : ℝ)) :
    HorizonSound (workAt (target.workRate node actual slope) 0 inputs.request.window.lower) target.threshold
      inputs.request.window.lower inputs.request.window.upper
      ((prepared.windows.run target node .zero).result target.expected) := by
  let start := inputs.request.window.lower
  let finish := inputs.request.window.upper
  let rate := target.workRate node actual slope
  let work := workAt rate 0 start
  have atStart : work start = 0 := by simp [work, workAt]
  have positive : (0 : ℝ) < (target.threshold : ℝ) := by exact_mod_cast target.thresholdPositive
  have initial : PrefixSound work target.threshold start start .zero := by
    refine ⟨le_rfl, ?_, target.thresholdPositive, target.thresholdPositive, ?_⟩
    · simp [atStart, Band.Encloses, TargetClock.zero]
    · intro time member
      have equal : time = (start : ℝ) := member.2.antisymm member.1
      simpa [equal, atStart] using positive
  have ordered : (start : ℝ) ≤ (finish : ℝ) := by exact_mod_cast prepared.windows.coverOrdered prepared.coverage
  have continuous : ContinuousOn work (Icc (start : ℝ) (finish : ℝ)) := by
    rw [← uIcc_of_le ordered]
    have primitive := intervalIntegral.continuousOn_primitive_interval' integrable
      (left_mem_uIcc (a := (start : ℝ)) (b := (finish : ℝ)))
    change ContinuousOn (fun time => 0 + ∫ instant in (start : ℝ)..time, rate instant) _
    simpa only [zero_add] using primitive
  have composed := prepared.windows.runSound prepared.chart target node runoff actual slope
    TargetClock.zero initial prepared.coverage integrable runtime
  exact Clock.resultSound composed target.expected continuous

/-- A row in the decoded original report has the horizon guarantee for its exact selected target. -/
theorem Checked.reportedTargetSound {selected documents limits} (checked : Checked selected documents limits)
    {name : String} {row : TargetReport} (member : (name, row) ∈ checked.report.targets) :
    ∃ prepared : Prepared checked.inputs, prepare checked.inputs = some prepared ∧
      ∃ target ∈ checked.inputs.targets, ∃ node : Fin checked.inputs.chart.cells.length,
        Prepared.targetNode checked.inputs.chart target = some node ∧ target.cell.name = name ∧
        ∀ (runoff actual : ℝ → Fin checked.inputs.chart.cells.length → ℝ) (slope : ℝ → ℝ),
          prepared.windows.Realizes prepared.chart target runoff actual slope →
          IntervalIntegrable (target.workRate node actual slope) volume
            (checked.inputs.request.window.lower : ℝ) (checked.inputs.request.window.upper : ℝ) →
          HorizonSound (workAt (target.workRate node actual slope) 0 checked.inputs.request.window.lower)
            target.threshold checked.inputs.request.window.lower checked.inputs.request.window.upper row := by
  obtain ⟨prepared, preparedExact, reportExact⟩ := checked.preparedReplay
  cases originalRows : checked.inputs.targets.mapM prepared.targetRow with
  | none => simp [Prepared.result, originalRows] at reportExact
  | some rows =>
    have rowsExact : rows = checked.report.targets := by
      simp only [Prepared.result, originalRows, Option.map_some, Option.some.injEq] at reportExact
      exact congrArg Report.targets reportExact
    rw [← rowsExact] at member
    obtain ⟨target, targetMember, originalRow⟩ := GeoLean.Wire.Graph.forall2_right
      (GeoLean.Wire.Graph.mapM_some_relation prepared.targetRow originalRows) member
    cases selectedNode : Prepared.targetNode checked.inputs.chart target with
    | none => simp [Prepared.targetRow, selectedNode] at originalRow
    | some node =>
      simp only [Prepared.targetRow, selectedNode, Option.map_some, Option.some.injEq, Prod.mk.injEq] at originalRow
      refine ⟨prepared, preparedExact, target, targetMember, node, selectedNode, originalRow.1, ?_⟩
      rw [← originalRow.2]
      exact prepared.targetSound target node

end

end GeoLean.RiverFormation.R01.InitiationOriginals
