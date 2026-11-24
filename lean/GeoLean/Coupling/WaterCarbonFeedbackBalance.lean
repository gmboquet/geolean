import GeoLean.Coupling.WaterCarbonFeedbackField
import GeoLean.Coupling.WaterCarbonFeedbackLedger

/-! Compare the original signed stock targets with the exact terminal and
dated baseline enclosures. A stopped run contributes no numerical bands.
The balance and measured-control decisions are individually retained. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackBalance

open GeoLean.Coupling.WaterCarbonFeedback (compareBand compareBand_sound differenceBand)
open GeoLean.Coupling.WaterCarbonFeedbackComparison (component scale segmentReference)
open GeoLean.Coupling.WaterCarbonFeedbackContinuation (onSegment)
open GeoLean.Coupling.WaterCarbonFeedbackDefect (candidate slope)
open GeoLean.Coupling.WaterCarbonFeedbackDynamics (Model)
open GeoLean.Coupling.WaterCarbonFeedbackField (combine combine_within)
open GeoLean.Coupling.WaterCarbonFeedbackLedger (Target DatedTarget)
open GeoLean.Coupling.WaterCarbonFeedbackResponse (roleBands roleBands_sound)
open GeoLean.Coupling.WaterCarbonFeedbackRunContinuation (EquationOnHorizon registered_enclosed)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Registered Segment Point RealPoint within_realBand)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked)
open GeoLean.Coupling.WaterCarbonFeedbackStock (State)
open GeoLean.Coupling.WaterCarbonFeedbackTransport (Transport Stage duration transport)
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open Set

private def coordinate {α : Type*} : State → α × α → α
  | .water, point => point.1
  | .carbon, point => point.2

private def scales (model : Model) : Point := (model.water.scale, model.carbon.scale)

private def centerAt (segment : Segment) (time : ℚ) : Point :=
  let elapsed := time - segment.interval.1
  let rates := slope segment
  (segment.left.1 + elapsed * rates.1, segment.left.2 + elapsed * rates.2)

private def radiusAt (stage : Stage) (time : ℚ) : ℚ :=
  if time = stage.segment.interval.2 then stage.enclosure.endpoint else stage.enclosure.tube

structure DatedBound where
  center : Point
  weighted : ℚ
  deriving DecidableEq

def datedBound (result : Transport) (time : ℚ) : Option DatedBound :=
  if result.stop = .complete then
    (result.stages.find? fun stage => decide (stage.segment.interval.1 ≤ time ∧
      time ≤ stage.segment.interval.2)).map fun stage =>
        ⟨centerAt stage.segment time, radiusAt stage time⟩
  else none

def DatedBound.admittedBand (bound : DatedBound) (model : Model) (tolerances : Point)
    (axis : State) : Option Band :=
  let center := coordinate axis bound.center
  let radius := bound.weighted * coordinate axis (scales model)
  if radius ≤ coordinate axis tolerances then some (center - radius, center + radius) else none

theorem datedBound_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {path : ℝ → RealPoint} (solution : registered.Solution .baseline path)
    {time : ℚ} {bound : DatedBound} (measured : datedBound (transport registered .baseline) time = some bound)
    (axis : State) :
    |component axis (path (time : ℝ) - Point.real bound.center)| ≤
      scale registered.model axis * (bound.weighted : ℝ) := by
  unfold datedBound at measured
  split at measured
  · rename_i complete
    obtain ⟨stage, selected, rfl⟩ := Option.map_eq_some_iff.mp measured
    have inTime : stage.segment.interval.1 ≤ time ∧ time ≤ stage.segment.interval.2 :=
      of_decide_eq_true (List.find?_some
        (p := fun item : Stage => decide (item.segment.interval.1 ≤ time ∧ time ≤ item.segment.interval.2)) selected)
    have equation : EquationOnHorizon registered.model path (registered.run .baseline).horizon :=
      ⟨solution.1, fun t ht _ => (solution.2.2.2 t ht).mono Ioi_subset_Ici_self⟩
    have enclosed := registered_enclosed registered stability .baseline path complete equation solution.2.1
    have localBound := enclosed.eachStage.for_stage (List.mem_of_find?_eq_some selected)
    let elapsed : ℝ := (time : ℝ) - stage.segment.interval.1
    have atTime : onSegment path stage.segment elapsed = path (time : ℝ) := by
      simp only [onSegment, elapsed, sub_add_cancel]
    have interpolate : segmentReference stage.segment elapsed = Point.real (centerAt stage.segment time) := by
      simp only [segmentReference, candidate, elapsed, sub_add_cancel, Point.real, centerAt,
        Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
    by_cases right : time = stage.segment.interval.2
    · have full : elapsed = (duration stage.segment : ℝ) := by simp only [elapsed, right, duration, Rat.cast_sub]
      have error := localBound.2.2 axis
      change |component axis (onSegment path stage.segment (duration stage.segment : ℝ) -
        segmentReference stage.segment (duration stage.segment : ℝ))| ≤ _ at error
      simpa only [← full, atTime, interpolate, radiusAt, if_pos right] using error
    · have inside : elapsed ∈ Icc 0 (duration stage.segment : ℝ) := by
        exact ⟨sub_nonneg.mpr (by exact_mod_cast inTime.1),
          by simpa only [elapsed, duration, Rat.cast_sub] using
            sub_le_sub_right (show (time : ℝ) ≤ stage.segment.interval.2 by exact_mod_cast inTime.2)
              (stage.segment.interval.1 : ℝ)⟩
      simpa only [atTime, interpolate, radiusAt, if_neg right] using localBound.2.1 elapsed inside axis
  · contradiction

private def datedBands (result : Transport) (model : Model) (tolerances : Point) (time : ℚ) :
    State → Option Band :=
  let selected := datedBound result time
  fun axis => selected.bind fun bound => bound.admittedBand model tolerances axis

def datedCoordinate {water carbon original} (registered : Registered water carbon original)
    (coordinateTolerance : Point) (time : ℚ) (axis : State) : Option Band :=
  datedBands (transport registered .baseline) registered.model coordinateTolerance time axis

theorem datedCoordinate_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {path : ℝ → RealPoint} (solution : registered.Solution .baseline path)
    {tolerances : Point} {time : ℚ} {band : Band} {axis : State}
    (admitted : datedCoordinate registered tolerances time axis = some band) :
    component axis (path (time : ℝ)) ∈ realBand band := by
  obtain ⟨bound, found, budget⟩ := Option.bind_eq_some_iff.mp admitted
  have error := datedBound_sound stability solution found axis
  unfold DatedBound.admittedBand at budget
  dsimp only at budget
  split at budget
  · rw [← Option.some.inj budget]
    exact within_realBand (by cases axis <;>
      simpa only [component, coordinate, Point.real, scale, scales, Prod.fst_sub, Prod.snd_sub,
        Rat.cast_mul, mul_comm] using error)
  · contradiction

structure StockComparison where
  expected : ℚ
  tolerance : ℚ
  residual : Option Band
  deriving DecidableEq

def StockComparison.decision (row : StockComparison) : Decision :=
  (row.residual.map fun band => compareBand band (-row.tolerance, row.tolerance)).getD .unresolved

def compare (expected tolerance : ℚ) (actual : Option Band) : StockComparison :=
  ⟨expected, tolerance, actual.map fun band => differenceBand band (expected, expected)⟩

theorem compare_sound (expected tolerance : ℚ) {actual : Option Band} {value : ℝ}
    (enclosed : ∀ band, actual = some band → value ∈ realBand band) :
    ((compare expected tolerance actual).decision = .within → |value - (expected : ℝ)| ≤ (tolerance : ℝ)) ∧
    ((compare expected tolerance actual).decision = .rejected → (tolerance : ℝ) < |value - (expected : ℝ)|) := by
  cases actual with
  | none => simp [compare, StockComparison.decision]
  | some band =>
      have bounds := enclosed band rfl
      have residual : value - (expected : ℝ) ∈ realBand (differenceBand band (expected, expected)) := by
        simp only [realBand, mem_Icc, differenceBand, Rat.cast_sub]
        exact ⟨sub_le_sub_right bounds.1 _, sub_le_sub_right bounds.2 _⟩
      have verdict := compareBand_sound (differenceBand band (expected, expected)) (-tolerance, tolerance) residual
      have absolute : value - (expected : ℝ) ∈ realBand (-tolerance, tolerance) ↔
          |value - (expected : ℝ)| ≤ (tolerance : ℝ) := by
        simp only [realBand, mem_Icc, Rat.cast_neg, abs_le]
      simpa only [compare, StockComparison.decision, Option.map_some, Option.getD_some, absolute,
        not_le] using verdict

private def compareCoordinate (expected tolerances : Point) (measured : State → Option Band) (axis : State) :
    StockComparison :=
  compare (coordinate axis expected) (coordinate axis tolerances) (measured axis)

def horizonComparison {water carbon original} (registered : Registered water carbon original)
    (expected tolerances : Point) (axis : State) : StockComparison :=
  compareCoordinate expected tolerances (fun state => (roleBands registered .baseline).map (coordinate state)) axis

def datedComparison {water carbon original} (registered : Registered water carbon original)
    (expected tolerances : Point) (time : ℚ) (axis : State) : StockComparison :=
  compareCoordinate expected tolerances (datedCoordinate registered water.model.operands.endpointTolerance time) axis

def StockComparison.Sound (row : StockComparison) (value : ℝ) : Prop :=
  (row.decision = .within → |value - (row.expected : ℝ)| ≤ (row.tolerance : ℝ)) ∧
  (row.decision = .rejected → (row.tolerance : ℝ) < |value - (row.expected : ℝ)|)

theorem horizonComparison_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {path : ℝ → RealPoint} (solution : registered.Solution .baseline path)
    (expected tolerances : Point) (axis : State) :
    (horizonComparison registered expected tolerances axis).Sound
      (component axis (path ((registered.run .baseline).horizon.2 : ℝ))) := by
  apply compare_sound
  intro band projected
  obtain ⟨bands, originalBands, same⟩ := Option.map_eq_some_iff.mp projected
  have physical := (roleBands_sound stability originalBands).2 path solution
  rw [← same]
  cases axis
  · exact physical.1
  · exact physical.2

theorem datedComparison_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {path : ℝ → RealPoint} (solution : registered.Solution .baseline path)
    (expected tolerances : Point) (time : ℚ) (axis : State) :
    (datedComparison registered expected tolerances time axis).Sound (component axis (path (time : ℝ))) :=
  compare_sound _ _ (fun _ admitted => datedCoordinate_sound stability solution admitted)

abbrev StockPair := StockComparison × StockComparison

private def pairDecision (rows : StockPair) : Decision := combine rows.1.decision rows.2.decision

inductive TerminalReview where
  | candidateOnly (point : Point)
  | enclosed (rows : StockPair)
  deriving DecidableEq

def TerminalReview.decision : TerminalReview → Decision
  | .candidateOnly _ => .within
  | .enclosed rows => pairDecision rows

structure Review where
  horizon : TerminalReview
  dated : List (ℚ × StockPair)
  waterControl : Decision
  carbonControl : Decision
  deriving DecidableEq

def Review.decisions (result : Review) : List Decision :=
  result.waterControl :: result.carbonControl :: result.horizon.decision ::
    result.dated.flatMap (fun row => [row.2.1.decision, row.2.2.decision])

def Review.decision (result : Review) : Decision :=
  result.decisions.foldr combine .within

private theorem fold_within {decisions : List Decision} :
    decisions.foldr combine .within = .within ↔ ∀ value ∈ decisions, value = .within := by
  induction decisions with
  | nil => simp
  | cons first rest ih =>
      simp only [List.foldr_cons, combine_within, ih, List.mem_cons]
      constructor
      · rintro ⟨firstWithin, restWithin⟩ value (rfl | member)
        · exact firstWithin
        · exact restWithin value member
      · intro all
        exact ⟨all first (Or.inl rfl), fun value member => all value (Or.inr member)⟩

theorem Review.within_each (result : Review) (within : result.decision = .within) :
    ∀ value ∈ result.decisions, value = .within :=
  fold_within.mp within

private theorem fold_rejected {decisions : List Decision} (adverse : .rejected ∈ decisions) :
    decisions.foldr combine .within = .rejected := by
  induction decisions with
  | nil => simp at adverse
  | cons first rest ih =>
      rcases List.mem_cons.mp adverse with rfl | later
      · simp only [List.foldr_cons]
        cases rest.foldr combine .within <;> rfl
      · simp only [List.foldr_cons, ih later]
        cases first <;> rfl

theorem Review.rejects_any (result : Review) (adverse : .rejected ∈ result.decisions) :
    result.decision = .rejected :=
  fold_rejected adverse

def review {water carbon original} {registered : Registered water carbon original} {sources pins}
    (ledger : WaterCarbonFeedbackLedger.Checked registered sources pins) : Option Review :=
  let baseline := registered.run .baseline
  let targets := ledger.targets
  let expected := targets.horizon.state baseline.opening.1
  let fieldWater := (WaterCarbonFeedbackField.review registered .water).decision
  let fieldCarbon := (WaterCarbonFeedbackField.review registered .carbon).decision
  match water.model.operands.balanceTolerance with
    | none =>
        if targets.dated.isEmpty ∧ baseline.terminal = expected then
          some ⟨.candidateOnly expected, [], fieldWater, fieldCarbon⟩
        else none
    | some tolerances =>
        let terminalBands := roleBands registered .baseline
        let terminal := compareCoordinate expected tolerances (fun axis => terminalBands.map (coordinate axis))
        let result := transport registered .baseline
        let dated := targets.dated.map fun row =>
          let target := row.target.state baseline.opening.1
          let measured := datedBands result registered.model water.model.operands.endpointTolerance row.time
          let atTime := compareCoordinate target tolerances measured
          (row.time, (atTime .water, atTime .carbon))
        some ⟨.enclosed (terminal .water, terminal .carbon), dated, fieldWater, fieldCarbon⟩

def Review.StockSound {water carbon original} (result : Review) (registered : Registered water carbon original)
    (path : ℝ → RealPoint) : Prop :=
  let baseline := registered.run .baseline
  (match result.horizon with
    | .candidateOnly expected => baseline.terminal = expected
    | .enclosed (waterRow, carbonRow) =>
        waterRow.Sound (path (baseline.horizon.2 : ℝ)).1 ∧ carbonRow.Sound (path (baseline.horizon.2 : ℝ)).2) ∧
  ∀ row ∈ result.dated, row.2.1.Sound (path (row.1 : ℝ)).1 ∧ row.2.2.Sound (path (row.1 : ℝ)).2

theorem review_sound {water carbon original} {registered : Registered water carbon original} {sources pins}
    (ledger : WaterCarbonFeedbackLedger.Checked registered sources pins)
    (stability : Checked registered.model) {path : ℝ → RealPoint} (solution : registered.Solution .baseline path)
    {result : Review} (accepted : review ledger = some result) :
    result.StockSound registered path := by
  cases limits : water.model.operands.balanceTolerance with
  | none =>
      let baseline := registered.run .baseline
      let target := ledger.targets.horizon.state baseline.opening.1
      by_cases legacy : ledger.targets.dated.isEmpty ∧ baseline.terminal = target
      · have exactResult :
            review ledger = some ⟨.candidateOnly target, [],
              (WaterCarbonFeedbackField.review registered .water).decision,
              (WaterCarbonFeedbackField.review registered .carbon).decision⟩ := by
          simp only [review, limits, baseline, target, if_pos legacy]
        rw [exactResult] at accepted
        rw [← Option.some.inj accepted]
        exact ⟨legacy.2, by simp⟩
      · have refused : review ledger = none := by
          simp only [review, limits, baseline, target, if_neg legacy]
        rw [refused] at accepted
        cases accepted
  | some tolerances =>
      unfold review at accepted
      simp only [limits, Option.some.injEq] at accepted
      rw [← accepted]
      refine ⟨⟨horizonComparison_sound stability solution _ tolerances .water,
        horizonComparison_sound stability solution _ tolerances .carbon⟩, ?_⟩
      intro row member
      obtain ⟨checkpoint, _, rfl⟩ := List.mem_map.mp member
      exact ⟨datedComparison_sound stability solution _ tolerances checkpoint.time .water,
        datedComparison_sound stability solution _ tolerances checkpoint.time .carbon⟩

end GeoLean.Coupling.WaterCarbonFeedbackBalance
