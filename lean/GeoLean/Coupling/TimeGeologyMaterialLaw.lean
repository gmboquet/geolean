import GeoLean.Coupling.TimeGeologyReceiverInput

/-! Replay the selected geological material and present transport laws on the
already reconstructed Time–Geology fit vertices. The host measures the original
files. The law's adoption, physical model and fit support remain premises. -/
namespace GeoLean.Coupling.TimeGeologyMaterialLaw

open GeoLean.Wire
open GeoLean.Coupling.TimeGeologyReceiverInput
  (Arms History Materials Original Plan Projection Slot Vertex)

private abbrev Object := List (String × Value)
private abbrev Regime := String × String

structure HistoricalLaw where
  facies : String
  opening : Materials
  rate : Materials

structure ModernLaw where
  targetAge : ℚ
  rate : Materials

structure PresentOriginal where
  policy : Original
  assumptionsPin : String

private def text? : Value → Option String
  | .string value => if value = "" then none else some value
  | _ => none

private def coefficients (fields : Object) (burial carbon sediment : String) : Option Materials := do
  let get := Fields.field? fields
  return ⟨← get burial >>= Fields.rational? 96, ← get carbon >>= Fields.rational? 96,
    ← get sediment >>= Fields.rational? 96⟩

private abbrev nonnegative (values : Materials) : Prop :=
  0 ≤ values.burial ∧ 0 ≤ values.carbon ∧ 0 ≤ values.drySediment

private def historicalLaw? (value : Value) : Option HistoricalLaw := do
  let row ← Fields.object? ["facies_id", "opening_burial_m", "opening_carbon_kg", "opening_dry_sediment_kg",
    "burial_m_per_bp_year", "retained_carbon_kg_per_bp_year", "retained_dry_sediment_kg_per_bp_year"] value
  let facies ← Fields.field? row "facies_id" >>= text?
  let opening ← coefficients row "opening_burial_m" "opening_carbon_kg" "opening_dry_sediment_kg"
  let rate ← coefficients row "burial_m_per_bp_year" "retained_carbon_kg_per_bp_year"
    "retained_dry_sediment_kg_per_bp_year"
  guard (nonnegative opening)
  guard (nonnegative rate)
  return ⟨facies, opening, rate⟩

/-- Bind the exact geological material laws to the selected original,
section, frame and full history roster. -/
def historicalLaws (frame sectionId pin : String) (histories : List String) (material : Original) :
    Option (List (String × HistoricalLaw)) := do
  guard (material.pin = pin)
  let row ← Fields.object? ["format", "frame", "section", "histories"] material.value
  let get := Fields.field? row
  get "format" >>= Fields.literal? "scicert-time-geology-materials/1"
  get "frame" >>= Fields.literal? frame
  get "section" >>= Fields.literal? sectionId
  let laws ← get "histories" >>= Fields.object? histories
  laws.mapM fun (name, value) => return (name, ← historicalLaw? value)

private def regime? (value : Value) : Option Regime := do
  let row ← Fields.object? ["case_id", "regime_cell"] value
  return (← Fields.field? row "case_id" >>= text?, ← Fields.field? row "regime_cell" >>= text?)

private def modernRate? (value : Value) : Option Materials := do
  let row ← Fields.object? ["burial_change_m_per_bp_year", "carbon_change_kg_per_bp_year",
    "dry_sediment_change_kg_per_bp_year"] value
  coefficients row "burial_change_m_per_bp_year" "carbon_change_kg_per_bp_year"
    "dry_sediment_change_kg_per_bp_year"

private def modernLaws? (plan : Plan) (histories : List String) (regimes : List Regime)
    (source : PresentOriginal) : Option (List (String × ModernLaw)) := do
  guard (plan.present = some source.policy.pin ∧ !regimes.isEmpty)
  let row ← Fields.object? ["format", "frame", "section", "younger_event", "target_reference_id",
    "target_age_bp_years", "receivers", "assumptions_sha256", "rates_by_history"] source.policy.value
  let get := Fields.field? row
  get "format" >>= Fields.literal? "scicert-time-geology-present-transport/2"
  get "frame" >>= Fields.literal? plan.frame
  get "section" >>= Fields.literal? plan.sectionId
  get "younger_event" >>= Fields.literal? plan.younger
  let _ ← get "target_reference_id" >>= text?
  get "assumptions_sha256" >>= Fields.literal? source.assumptionsPin
  let selected ← get "receivers" >>= Fields.array? regime?
  guard (List.Perm selected regimes)
  let target ← get "target_age_bp_years" >>= Fields.rational? 96
  guard (target ≤ 0)
  let rates ← get "rates_by_history" >>= Fields.object? histories
  rates.mapM fun (name, value) => return (name, ⟨target, ← modernRate? value⟩)

/-- Apply one dated signed material increment to all three conserved channels. -/
def materialAt (opening rate : Materials) (duration : ℚ) : Materials :=
  ⟨opening.burial + rate.burial * duration, opening.carbon + rate.carbon * duration,
    opening.drySediment + rate.drySediment * duration⟩

private def inheritedMatches (law : HistoricalLaw) (vertex : Vertex) : Bool :=
  decide (vertex.duration = vertex.older - vertex.younger ∧ 0 ≤ vertex.duration ∧
    vertex.materials = materialAt law.opening law.rate vertex.duration)

private def continuationMatches (modern : Option ModernLaw) (vertex : Vertex) : Bool :=
  match modern, vertex.present with
  | none, none => true
  | some law, some observed =>
    let elapsed := vertex.younger - law.targetAge
    decide (observed.targetAge = law.targetAge ∧ observed.duration = elapsed ∧ 0 ≤ elapsed ∧
      observed.materials = materialAt vertex.materials law.rate elapsed ∧
      nonnegative observed.materials)
  | _, _ => false

/-- Check the exact historical amount and independently selected optional modern
amount, keeping their durations and the signed rate distinct. -/
def vertexMatches (law : HistoricalLaw) (modern : Option ModernLaw) (vertex : Vertex) : Bool :=
  inheritedMatches law vertex && continuationMatches modern vertex

theorem inherited_exact {law modern vertex} (checked : vertexMatches law modern vertex = true) :
    vertex.duration = vertex.older - vertex.younger ∧ 0 ≤ vertex.duration ∧
      vertex.materials = materialAt law.opening law.rate vertex.duration := by
  have accepted : inheritedMatches law vertex = true := (Bool.and_eq_true_iff.mp checked).1
  exact of_decide_eq_true accepted

theorem continuation_exact {law modern vertex observed}
    (selected : vertex.present = some observed) (checked : vertexMatches law (some modern) vertex = true) :
    observed.targetAge = modern.targetAge ∧ observed.duration = vertex.younger - modern.targetAge ∧
      0 ≤ observed.duration ∧ observed.materials = materialAt vertex.materials modern.rate observed.duration ∧
      nonnegative observed.materials := by
  have accepted := (Bool.and_eq_true_iff.mp checked).2
  unfold continuationMatches at accepted
  rw [selected] at accepted
  have exactAmounts : observed.targetAge = modern.targetAge ∧
      observed.duration = vertex.younger - modern.targetAge ∧ 0 ≤ vertex.younger - modern.targetAge ∧
      observed.materials = materialAt vertex.materials modern.rate (vertex.younger - modern.targetAge) ∧
      nonnegative observed.materials := of_decide_eq_true accepted
  obtain ⟨age, duration, nonnegativeTime, amounts, signs⟩ := exactAmounts
  exact ⟨age, duration, duration ▸ nonnegativeTime, duration ▸ amounts, signs⟩

private def historyMatches (historical : List (String × HistoricalLaw))
    (modern : Option (List (String × ModernLaw))) (history : History) : Option Unit := do
  let law ← historical.lookup history.id
  let selected ← modern.mapM fun laws => laws.lookup history.id
  guard (history.facies = law.facies)
  let vertices := history.cells.flatMap (·.vertices)
  guard (history.cells.isEmpty || vertices.any (fun vertex => decide (0 < vertex.duration)))
  guard (vertices.all (vertexMatches law selected))

/-- Recheck each arm independently under its original face, duration and
material laws. The two arms share a history law exactly where its ID agrees.
Example callers use `TimeGeologyReceiverInput.project` as the source of rows. -/
def replay (plan : Plan) (slots : List Slot) (rows : List (Bool × Arms Projection)) (materials : Original)
    (present : Option PresentOriginal) : Option Unit := do
  guard (slots.length = rows.length ∧ !rows.isEmpty)
  let histories := (rows.flatMap fun (_, arms) => arms.baseline.histories ++ arms.changed.histories)
  let names := (histories.map (·.id)).eraseDups
  let historical ← historicalLaws plan.frame plan.sectionId plan.materials names materials
  let modernSlots := (slots.filter (·.present)).map fun slot => (slot.caseId, slot.regime)
  let modern ← match present with
    | none => do
      guard (plan.present.isNone ∧ modernSlots.isEmpty)
      pure none
    | some source => some <$> modernLaws? plan names modernSlots source
  for (slot, isPresent, arms) in slots.zip rows do
    guard (slot.present = isPresent)
    let transport := if isPresent then modern else none
    for history in arms.baseline.histories ++ arms.changed.histories do
      historyMatches historical transport history

end GeoLean.Coupling.TimeGeologyMaterialLaw
