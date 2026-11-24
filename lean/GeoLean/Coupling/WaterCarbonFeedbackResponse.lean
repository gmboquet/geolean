import GeoLean.Coupling.WaterCarbonFeedbackExistence

/-! Compute the model response to either registered control using the peer's
terminal enclosure. Only completed runs within both original endpoint error
budgets can contribute to a response enclosure. -/
namespace GeoLean.Coupling.WaterCarbonFeedbackResponse

open GeoLean.Coupling.WaterCarbonFeedback (compareBand compareBand_sound differenceBand)
open GeoLean.Coupling.WaterCarbonFeedbackExistence (endpoint_of_complete)
open GeoLean.Coupling.WaterCarbonFeedbackRuns (Registered Role RealPoint)
open GeoLean.Coupling.WaterCarbonFeedbackStability (Checked)
open GeoLean.Coupling.WaterCarbonFeedbackStock (State)
open GeoLean.Coupling.WaterCarbonFeedbackTransport (Transport transport)
open GeoLean.Validation.RegisteredAllowanceCriteria (Decision)
open GeoLean.Validation.SharedSystematicConsistency (Band realBand)
open Set

def roleBands {water carbon original} (registered : Registered water carbon original) (role : Role) :
    Option (Band × Band) :=
  (transport registered role).finalRadius.bind (registered.admittedEndpointBands role)

theorem roleBands_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {role : Role} {bands : Band × Band}
    (admitted : roleBands registered role = some bands) :
    (∃ state, registered.Solution role state) ∧
    ∀ state : ℝ → RealPoint, registered.Solution role state →
      let finish : ℝ := (registered.run role).horizon.2
      (state finish).1 ∈ realBand bands.1 ∧ (state finish).2 ∈ realBand bands.2 := by
  obtain ⟨radius, retained, bounded⟩ := Option.bind_eq_some_iff.mp admitted
  have complete : (transport registered role).stop = .complete := by
    by_contra stopped
    simp [Transport.finalRadius, guard, stopped] at retained
  let certificate := endpoint_of_complete registered stability role complete
  have same : certificate.val.weighted = radius :=
    Option.some.inj (certificate.property.symm.trans retained)
  refine ⟨certificate.val.existence, fun state solution => certificate.val.admittedBands_sound ?_ solution⟩
  change registered.admittedEndpointBands role certificate.val.weighted = some bands
  simpa only [same] using bounded

def changedRole : State → Role
  | .water => .changedWater
  | .carbon => .changedCarbon

/-- A water control is evaluated on carbon and a carbon control on water. -/
def peer {α : Type*} : State → (α × α) → α
  | .water, coords => coords.2
  | .carbon, coords => coords.1

structure Review where
  candidate : ℚ
  required : Band
  enclosure : Option Band

def Review.decision (review : Review) : Decision :=
  (review.enclosure.map fun band => compareBand band review.required).getD .unresolved

def review {water carbon original} (registered : Registered water carbon original) (control : State) : Review :=
  let changed := changedRole control
  let candidate := peer control (registered.run changed).terminal - peer control (registered.run .baseline).terminal
  let required := match control with
    | .water => water.model.operands.requiredResponse
    | .carbon => carbon.model.operands.requiredResponse
  let enclosure := do
    let before ← roleBands registered .baseline
    let after ← roleBands registered changed
    return differenceBand (peer control after) (peer control before)
  ⟨candidate, required, enclosure⟩

def actualResponse {water carbon original} (registered : Registered water carbon original) (control : State)
    (baseline changed : ℝ → RealPoint) : ℝ :=
  peer control (changed (registered.run (changedRole control)).horizon.2) -
    peer control (baseline (registered.run .baseline).horizon.2)

private theorem difference_contains {baseline changed : Band} {before after : ℝ}
    (base : before ∈ realBand baseline) (other : after ∈ realBand changed) :
    after - before ∈ realBand (differenceBand changed baseline) := by
  simp only [realBand, mem_Icc, differenceBand, Rat.cast_sub]
  exact ⟨sub_le_sub other.1 base.2, sub_le_sub other.2 base.1⟩

theorem review_enclosure_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {control : State} {band : Band}
    (enclosed : (review registered control).enclosure = some band) :
    (∃ baseline changed,
      registered.Solution .baseline baseline ∧ registered.Solution (changedRole control) changed) ∧
    ∀ baseline changed, registered.Solution .baseline baseline →
      registered.Solution (changedRole control) changed →
      actualResponse registered control baseline changed ∈ realBand band := by
  obtain ⟨baseBands, base, following⟩ := Option.bind_eq_some_iff.mp enclosed
  obtain ⟨changedBands, changed, interval⟩ := Option.bind_eq_some_iff.mp following
  have exactBand : differenceBand (peer control changedBands) (peer control baseBands) = band :=
    Option.some.inj interval
  have original := roleBands_sound stability base
  have controlled := roleBands_sound stability changed
  obtain ⟨exampleBase, baseSolution⟩ := original.1
  obtain ⟨exampleChanged, changedSolution⟩ := controlled.1
  refine ⟨⟨exampleBase, exampleChanged, baseSolution, changedSolution⟩, ?_⟩
  intro before after basePath changedPath
  have beforeBands := original.2 before basePath
  have afterBands := controlled.2 after changedPath
  rw [← exactBand]
  cases control
  · exact difference_contains beforeBands.2 afterBands.2
  · exact difference_contains beforeBands.1 afterBands.1

theorem review_decision_sound {water carbon original} {registered : Registered water carbon original}
    (stability : Checked registered.model) {control : State} {baseline changed : ℝ → RealPoint}
    (base : registered.Solution .baseline baseline) (other : registered.Solution (changedRole control) changed) :
    let result := review registered control
    let actual := actualResponse registered control baseline changed
    (result.decision = .within → actual ∈ realBand result.required) ∧
    (result.decision = .rejected → actual ∉ realBand result.required) := by
  dsimp only
  cases h : (review registered control).enclosure with
  | none => simp [Review.decision, h]
  | some band =>
      have bounded := (review_enclosure_sound stability h).2 baseline changed base other
      simpa only [Review.decision, h, Option.map_some, Option.getD_some] using
        compareBand_sound band (review registered control).required bounded

end GeoLean.Coupling.WaterCarbonFeedbackResponse
